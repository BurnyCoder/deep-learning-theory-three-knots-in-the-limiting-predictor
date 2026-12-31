import KnotAudit

/-!
# Additional checks on the closed-interval knot question

The two inputs to the audit are imported without edits. The points counted here
are points of failure of mathlib's ordinary real differentiability predicate.
We also remove the original specialization to two integer indices.

The smoothing, cutoff, and temperature are all real parameters. Values outside
the parameter range are clamped only to make the definitions total. On
τ ≥ 1, β ≥ 1, m ≥ 2 the definitions use those parameters exactly.
-/

noncomputable section
namespace LimitCheck
open Filter Topology Real ThreeKnots ThreeKnots.Partition

/-- No function tending to a finite plateau satisfies the printed global
lower inequality (3.8) at any fixed smoothing parameter. -/
theorem incompatible {g : ℝ → ℝ} {a : ℝ} (h : Tendsto g atTop (𝓝 a)) (τ : ℝ) :
    ¬ ∀ z, max z 0 - 1/τ ≤ g z := by
  intro H
  obtain ⟨z,hu,hz⟩ := ((h.eventually (gt_mem_nhds (show a < a+1 by linarith))).and
    (eventually_gt_atTop (a+1+1/τ))).exists
  change g z < a + 1 at hu
  linarith [H z, le_max_left z (0:ℝ)]

/-- A genuine change of slope cannot have a two-sided derivative. -/
theorem corner {f : Signal} {t : ℝ} (h : Knot f t) : ¬ DifferentiableAt ℝ f t := by
  obtain ⟨l,r,hne,d,hd,hs⟩ := h
  intro H
  have ha := hasDerivAt_iff_tendsto_slope.mp H.hasDerivAt
  have hl : Tendsto (slope f t) (𝓝[<] t) (𝓝 l) := by
    refine tendsto_const_nhds.congr' ?_
    have ha' : ∀ᶠ u in 𝓝[<] t, t-d < u :=
      nhdsWithin_le_nhds (lt_mem_nhds (by linarith : t-d < t))
    have hb' : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
    filter_upwards [ha',hb'] with u hu hut
    have e := (hs (t-u) (by linarith) (by linarith)).1
    rw [sub_sub_cancel] at e
    rw [slope_def_field,e]
    exact (eq_div_iff (sub_ne_zero.mpr hut.ne)).mpr (by ring)
  have hr : Tendsto (slope f t) (𝓝[>] t) (𝓝 r) := by
    refine tendsto_const_nhds.congr' ?_
    have ha' : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
    have hb' : ∀ᶠ u in 𝓝[>] t, u < t+d :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith : t < t+d))
    filter_upwards [ha',hb'] with u hu hut
    have e := (hs (u-t) (by linarith) (by linarith)).2
    rw [add_sub_cancel] at e
    rw [slope_def_field,e]
    exact (eq_div_iff (sub_ne_zero.mpr hu.ne')).mpr (by ring)
  exact hne ((tendsto_nhds_unique hl (ha.mono_left (nhdsLT_le_nhdsNE t))).trans
    (tendsto_nhds_unique (ha.mono_left (nhdsGT_le_nhdsNE t)) hr))

/-- The converse uses the actual local affine pieces, so there is no
assumption that arbitrary nondifferentiable functions have corners. -/
theorem spline_test {f : Signal} (hf : KnotAudit.Spline f) (t : ℝ) :
    ¬ DifferentiableAt ℝ f t ↔ Knot f t := by
  refine ⟨fun h => ?_, corner⟩
  obtain ⟨l,r,d,hd,hs⟩ := hf.2 t
  refine ⟨l,r,?_,d,hd,hs⟩
  intro he
  subst r
  apply h
  have H : DifferentiableAt ℝ (fun y : ℝ => f t + l * (y - t)) t := by fun_prop
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by linarith : t-d < t) (by linarith : t < t+d)]
    with y hy
  obtain ⟨h₁,h₂⟩ := hy
  rcases le_total y t with hyt|hyt
  · have eq := (hs (t-y) (by linarith) (by linarith)).1
    rw [sub_sub_cancel] at eq
    rw [eq]
    ring
  · have eq := (hs (y-t) (by linarith) (by linarith)).2
    rw [add_sub_cancel] at eq
    exact eq

theorem derivative_check (x : ℝ) :
    ¬ DifferentiableAt ℝ target x ↔ x = -12/5 ∨ x = 5/12 ∨ x = 3/4 :=
  (spline_test KnotAudit.target_spline x).trans (knot_iff x)

/-- A direct check of the printed formula in terms of standard max. -/
theorem explicit_formula (x : ℝ) :
    target x = (-max (-5*x-12) 0 / 13 + max (3-4*x) 0 / 5 + max (12*x-5) 0 / 13) / 3 := by
  unfold target phi A B C
  dsimp only
  rw [show -5/13*x + -12/13 = 1/13 * (-5*x-12) by ring,
      show -4/5*x + 3/5 = 1/5 * (3-4*x) by ring,
      show 12/13*x + -5/13 = 1/13 * (12*x-5) by ring,
      relu_mul _ _ (by norm_num : (0:ℝ) ≤ 1/13),
      relu_mul _ _ (by norm_num : (0:ℝ) ≤ 1/5),
      relu_mul _ _ (by norm_num : (0:ℝ) ≤ 1/13)]
  unfold relu
  ring

/-! ## Real smoothing limit at each fixed cutoff and temperature -/

abbrev Pair := ℝ × ℝ

def high (u : ℝ) : ℝ := max 1 u
def size (q : Pair) : ℝ := max 2 q.2
def temperature (q : Pair) : ℝ := (high q.1)⁻¹
theorem hhigh (u : ℝ) : 1 ≤ high u := le_max_left _ _
theorem phigh (u : ℝ) : 0 < high u := zero_lt_one.trans_le (hhigh u)
theorem hsize (q : Pair) : 2 ≤ size q := le_max_left _ _
theorem psize (q : Pair) : 0 < size q := lt_of_lt_of_le (by norm_num) (hsize q)
theorem high_top : Tendsto high atTop atTop :=
  tendsto_atTop_mono (f := id) (fun u => le_max_right (1:ℝ) u) tendsto_id

def smooth (q : Pair) (τ : ℝ) := smoothCap (size q) (high τ) (hsize q) (hhigh τ)
def hard (q : Pair) := capped (size q) (psize q)

theorem shoulder_real {m : ℝ} (hm : 1 ≤ m) (v : ℝ) :
    Tendsto (fun u => shoulder m (high u)⁻¹ v) atTop (𝓝 (min (relu v) m)) := by
  have hh : Tendsto (fun u => min (relu v) (m-(high u)⁻¹)) atTop
      (𝓝 (min (relu v) m)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := relu v)).min
      ((tendsto_const_nhds (x := m)).sub high_top.inv_tendsto_atTop)
  apply hh.squeeze tendsto_const_nhds
  · intro u
    unfold shoulder
    exact min_le_min le_rfl (le_max_left _ _)
  · intro u
    have hu := shoulder_props (inv_pos.mpr (phigh u)).le
      ((inv_le_one_of_one_le₀ (hhigh u)).trans hm) v
    exact le_min hu.2.2.1 hu.2.1

theorem rounded_real {m : ℝ} (hm : 1 ≤ m) (v : ℝ) :
    Tendsto (fun u => rounded m (high u)⁻¹ v) atTop (𝓝 (clip m v)) := by
  have he : min (relu v) m - min (relu (-v)) m = clip m v := by
    unfold relu clip
    rcases le_total v 0 with hv|hv
    · rw [max_eq_right hv, max_eq_left (neg_nonneg.mpr hv), min_eq_left (by linarith : 0 ≤ m),
        min_eq_right (by linarith : v ≤ m)]
      rcases le_total (-v) m with h|h
      · rw [min_eq_left h,max_eq_right (by linarith : -m ≤ v)]; ring
      · rw [min_eq_right h,max_eq_left (by linarith : v ≤ -m)]; ring
    · rw [max_eq_left hv, max_eq_right (neg_nonpos.mpr hv), min_eq_left (by linarith : 0 ≤ m),
        sub_zero,max_eq_right (le_min (by linarith) (by linarith)), min_comm]
  rw [← he]
  exact (shoulder_real hm v).sub (shoulder_real hm (-v))

theorem feature_real (q : Pair) (p : Params) (x : ℝ) :
    Tendsto (fun τ => (smooth q τ).neuron p x) atTop (𝓝 ((hard q).neuron p x)) := by
  let m := size q
  have hm : 1 ≤ m := le_trans (by norm_num) (hsize q)
  let z (u : ℝ) := rounded m (high u)⁻¹ p.2.1 * x + p.2.2
  let b := clip m p.2.1 * x + p.2.2
  have hz : Tendsto z atTop (𝓝 b) := ((rounded_real hm p.2.1).mul_const x).add_const p.2.2
  have hr : Tendsto (fun u => relu (z u)) atTop (𝓝 (relu b)) := hz.max tendsto_const_nhds
  have hs : Tendsto (fun u => soft (high u) (z u)) atTop (𝓝 (relu b)) := by
    have hu := hr.add high_top.inv_tendsto_atTop
    rw [add_zero] at hu
    exact hr.squeeze hu (fun u => (soft_bound (phigh u) _).1)
      (fun u => (soft_bound (phigh u) _).2)
  have he : cap m (relu b) = cap m b := by
    rcases le_total b 0 with hb|hb
    · rw [show relu b = 0 from max_eq_right hb, cap_exact (sq_nonneg m),
        cap_exact (hb.trans (sq_nonneg m)), show relu b = 0 from max_eq_right hb]
      simp [relu]
    · rw [show relu b = b from max_eq_left hb]
  exact (rounded_real hm p.1).mul (((cap_cont m).tendsto' _ _ he).comp hs)

variable {s : ℝ}

def asModel (hs : 0 < s) (q : Pair) (U : Approximation)
    (hc : Continuous U.act) (hb : ∀ t, |U.act t| ≤ 2*(size q)^2) (hm : U.m = size q) :
    Model where
  s := s
  T := temperature q
  K := U.neuron
  hs := hs
  ht := inv_pos.mpr (phigh _)
  cont := fun _ => (U.cont.comp continuous_fst).mul (hc.comp
    (((U.cont.comp (continuous_fst.comp continuous_snd)).mul continuous_const).add
      (continuous_snd.comp continuous_snd)))
  bounded := by
    refine ⟨size q * (2*(size q)^2), fun p x => ?_⟩
    unfold Approximation.neuron
    rw [abs_mul, ← hm]
    exact mul_le_mul (U.bounded _) (by rw [hm]; apply hb) (abs_nonneg _) U.pos.le

def before (hs : 0 < s) (q : Pair) (u : ℝ) :=
  asModel hs q (smooth q u) ((cap_cont _).comp (soft_cont _)) (fun t => by
    change |cap (size q) (soft (high u) t)| ≤ _
    rw [abs_of_nonneg (cap_nn _ _)]
    exact (cap_sandwich _ _).2.2) rfl

def after (hs : 0 < s) (q : Pair) :=
  asModel hs q (hard q) (cap_cont (size q)) (fun t => by
    change |cap (size q) t| ≤ _
    rw [abs_of_nonneg (cap_nn _ _)]
    exact (cap_sandwich _ _).2.2) rfl

def selected (d : Model) := d.density d.minimizer.choose

theorem selected_gibbs (d : Model) : Gibbs d.s d.T d.K (selected d) :=
  d.gibbs_of_min _ d.minimizer.choose_spec

theorem inner (hs : 0 < s) (q : Pair) (x : ℝ) :
    Tendsto (fun τ => output (selected (before hs q τ)) (smooth q τ).neuron x)
      atTop (𝓝 (output (selected (after hs q)) (hard q).neuron x)) := by
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro u hu
  let D := fun n => before hs q (u n)
  have hc : Converges D (after hs q) := by
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, fun p y => (feature_real q p y).comp hu⟩
    refine ⟨size q * (2*(size q)^2), fun n p y => ?_⟩
    change |(smooth q (u n)).neuron p y| ≤ _
    unfold Approximation.neuron
    rw [abs_mul]
    refine mul_le_mul ((smooth q (u n)).bounded _) ?_ (abs_nonneg _) (psize q).le
    let t := (smooth q (u n)).clip p.2.1 * y + p.2.2
    change |cap (size q) (soft (high (u n)) t)| ≤ _
    rw [abs_of_nonneg (cap_nn _ _)]
    exact (cap_sandwich _ _).2.2
  exact hc.predictions (V := fun n => (D n).minimizer.choose)
    (v := (after hs q).minimizer.choose) (fun n => (D n).minimizer.choose_spec)
    (after hs q).minimizer.choose_spec x

/-! ## Outer limit and the quantifiers over minimizers -/

theorem outer (hs : 0 < s) (x : ℝ) :
    Tendsto (fun q => output (selected (after hs q)) (hard q).neuron x)
      ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 (target x)) := by
  have ht : Tendsto temperature ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := high_top.inv_tendsto_atTop.comp tendsto_fst
  have hm : Tendsto size ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) atTop :=
    tendsto_atTop_mono (f := Prod.snd) (fun q => le_max_right (2:ℝ) q.2) tendsto_snd
  have h := gibbs_limit (U := hard) (ρ := fun q => selected (after hs q)) hs ht hm
    tendsto_const_nhds (Eventually.of_forall (fun q => selected_gibbs (after hs q)))
  exact tendsto_pi_nhds.mp h.fst_nhds x

/-- All three parameters may tend to infinity independently in the joint limit. -/
theorem joint (hs : 0 < s) (x : ℝ) :
    Tendsto (fun q : Pair × ℝ => output (selected (before hs q.1 q.2))
      (smooth q.1 q.2).neuron x) (((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) ×ˢ atTop) (𝓝 (target x)) := by
  have ht : Tendsto temperature ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := high_top.inv_tendsto_atTop.comp tendsto_fst
  have hm : Tendsto size ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) atTop :=
    tendsto_atTop_mono (f := Prod.snd) (fun q => le_max_right (2:ℝ) q.2) tendsto_snd
  have h := gibbs_limit (U := fun j : Pair × ℝ => smooth j.1 j.2)
    (ρ := fun j => selected (before hs j.1 j.2)) (l := ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) ×ˢ atTop) hs
    (ht.comp tendsto_fst) (hm.comp tendsto_fst) (high_top.inv_tendsto_atTop.comp tendsto_snd)
    (Eventually.of_forall (fun j => selected_gibbs (before hs j.1 j.2)))
  exact tendsto_pi_nhds.mp h.fst_nhds x

def Optimal (s : ℝ) (ρ : Pair → ℝ → Density) (η : Pair → Density) : Prop :=
  (∀ q τ, Minimizes s (temperature q) (smooth q τ).neuron (ρ q τ)) ∧
  (∀ q, Minimizes s (temperature q) (hard q).neuron (η q))

/-- The order of the iterated limit is important. The joint limit alone
would not give the inner limit at fixed inverse temperature and cutoff. -/
theorem real_parameters (hs : 0 < s) :
    (∃ ρ η, Optimal s ρ η) ∧
    (∀ ρ η, Optimal s ρ η →
      (∀ q x, Tendsto (fun τ => output (ρ q τ) (smooth q τ).neuron x)
        atTop (𝓝 (output (η q) (hard q).neuron x))) ∧
      (∀ x, Tendsto (fun q => output (η q) (hard q).neuron x)
        ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 (target x))) ∧
      (∀ x, Tendsto (fun j : Pair × ℝ => output (ρ j.1 j.2) (smooth j.1 j.2).neuron x)
        (((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) ×ˢ atTop) (𝓝 (target x)))) ∧
    (∀ t, ¬ DifferentiableAt ℝ target t ↔ t = -12/5 ∨ t = 5/12 ∨ t = 3/4) := by
  refine ⟨⟨fun q u => selected (before hs q u), fun q => selected (after hs q),
    fun q u => (selected_gibbs (before hs q u)).minimizes,
    fun q => (selected_gibbs (after hs q)).minimizes⟩, ?_, derivative_check⟩
  intro ρ η h
  have h₁ (q : Pair) (u : ℝ) :
      output (ρ q u) (smooth q u).neuron =
        output (selected (before hs q u)) (smooth q u).neuron :=
    KnotAudit.any_prediction (selected_gibbs (before hs q u)) (h.1 q u)
  have h₂ (q : Pair) :
      output (η q) (hard q).neuron = output (selected (after hs q)) (hard q).neuron :=
    KnotAudit.any_prediction (selected_gibbs (after hs q)) (h.2 q)
  simp only [h₁,h₂]
  exact ⟨inner hs, outer hs, joint hs⟩

/-! ## The existence of moving approximants is a different statement

Use the absolute error with its actual inner limit. There is just one family
of approximants for the entire finite grid. No member depends on τ. -/

open KnotAudit

def IteratedError {ι : Type*} (L : Filter ι) (grid : Finset (ℝ × ℝ))
    (F : ι → Signal) (P : ι → ℝ → Signal) : Prop :=
  ∀ c ∈ grid, ∀ x : ℝ, c.1 ≤ x → x ≤ c.2 →
    ∃ e : ι → ℝ, (∀ i, Tendsto (fun u => |F i x - P i u x|) atTop (𝓝 (e i))) ∧
      Tendsto e L (𝓝 0)

/-- If the smoothed predictions themselves have inner limits, a theorem
of the form of Theorem 2 with the paper's endpoint rule implies its
two-knot version. The input data and outer parameter space are arbitrary. -/
theorem two_from_three {ι : Type*} {L : Filter ι} (grid : Finset (ℝ × ℝ))
    (F : ι → Signal) (P : ι → ℝ → Signal) (H : ι → Signal)
    (ε : ι → ℝ) (hp : ∀ i, 0 < ε i) (hε : Tendsto ε L (𝓝 0))
    (hi : ∀ i x, Tendsto (fun u => P i u x) atTop (𝓝 (H i x)))
    (hs : ∀ i, Spline (F i)) (ha : ∀ i, ∀ c ∈ grid, Allowed (F i) c.1 c.2)
    (he : IteratedError L grid F P) :
    ∃ G : ι → Signal, (∀ i, Spline (G i)) ∧
      (∀ i, ∀ c ∈ grid, AtMostTwo (G i) c.1 c.2) ∧ IteratedError L grid G P := by
  have ho : ∀ c ∈ grid, ∀ x : ℝ, c.1 ≤ x → x ≤ c.2 →
      Tendsto (fun i => dist (F i x) (H i x)) L (𝓝 0) := by
    intro c hc x hx hy
    obtain ⟨e,hi',he'⟩ := he c hc x hx hy
    have eq : e = fun i => dist (F i x) (H i x) := by
      funext i
      have h := inner_distance (hi i x) (F i x)
      simp only [Real.dist_eq] at h ⊢
      exact tendsto_nhds_unique (hi' i) h
    rwa [eq] at he'
  obtain ⟨G,hG,h2,hout⟩ := improve_family grid F H ε hp hε hs ha ho
  refine ⟨G,hG,h2,?_⟩
  intro c hc x hx hy
  refine ⟨fun i => dist (G i x) (H i x), ?_, hout c hc x hx hy⟩
  intro i
  simpa only [Real.dist_eq] using inner_distance (hi i x) (G i x)

/-- A full real-parameter instance for any choice of minimizers. -/
theorem two_for_the_example (hs : 0 < s) (B : ℝ)
    (ρ : Pair → ℝ → Density) (η : Pair → Density) (h : Optimal s ρ η) :
    (¬ AtMostTwo target (-12/5) (3/4)) ∧
    ∃ G : Pair → Signal, (∀ q, Spline (G q)) ∧
      (∀ q, ∀ c ∈ cells B, AtMostTwo (G q) c.1 c.2) ∧
      IteratedError ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (cells B) G (fun q τ => output (ρ q τ) (smooth q τ).neuron) := by
  obtain ⟨hi,ho,_⟩ := (real_parameters hs).2.1 ρ η h
  have ht : Tendsto temperature ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := high_top.inv_tendsto_atTop.comp tendsto_fst
  refine ⟨limit_requires_three, two_from_three (cells B) (fun _ => target) _
    (fun q => output (η q) (hard q).neuron) temperature (fun q => inv_pos.mpr (phigh q.1))
    ht hi (fun _ => target_spline) (fun _ => target_allowed B) ?_⟩
  intro c _ x _ _
  refine ⟨fun q => dist (target x) (output (η q) (hard q).neuron x), ?_, ?_⟩
  · intro q
    simpa only [Real.dist_eq] using inner_distance (hi q x) (target x)
  · simpa only [dist_self] using (tendsto_const_nhds (x := target x)).dist (ho x)

end LimitCheck
end

#print axioms LimitCheck.incompatible
#print axioms LimitCheck.explicit_formula
#print axioms LimitCheck.derivative_check
#print axioms LimitCheck.real_parameters
#print axioms LimitCheck.two_from_three
#print axioms LimitCheck.two_for_the_example
