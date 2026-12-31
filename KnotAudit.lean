import ThreeKnots

/-!
# Independent checks of the three-knot example

This supplement imports the original file unchanged. The general translation
argument below is new to the audit. It concerns approximating splines only.
It does not assume a neural-network convergence theorem.
-/

noncomputable section
namespace KnotAudit
open ThreeKnots Filter Topology Metric

/-- Check the data as printed in the note, rather than using its numerical plot. -/
theorem exact_labels :
    y₀ (1/100) = 2591/2600 ∧ y₁ (1/100) = 1717/1800 ∧
    y₂ (1/100) = 236/4875 ∧ y₃ (1/100) = 2564/4875 := by
  norm_num [y₀, y₁, y₂, y₃, target, phi, A, B, C, relu, max_def]

/-- Every point has an affine formula on each side, possibly with equal slopes.
This allows locally finite splines, including finite continuous splines. -/
def Spline (f : Signal) : Prop :=
  Continuous f ∧ ∀ t : ℝ, ∃ l r d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 ≤ h → h ≤ d →
    f (t-h) = f t - l*h ∧ f (t+h) = f t + r*h

/-- On a closed interval every ordered triple must use both endpoints.
This also excludes four knots by applying it to the first three. -/
def Allowed (f : Signal) (a b : ℝ) : Prop :=
  ∀ u v w : ℝ, a ≤ u → u < v → v < w → w ≤ b →
    Knot f u → Knot f v → Knot f w → u = a ∧ w = b

/-- No strictly ordered triple of knots on the closed interval. -/
def AtMostTwo (f : Signal) (a b : ℝ) : Prop :=
  ∀ u v w : ℝ, a ≤ u → u < v → v < w → w ≤ b →
    Knot f u → Knot f v → Knot f w → False

def move (f : Signal) (d x : ℝ) : ℝ := f (x-d)

theorem move_knot (f : Signal) (d t : ℝ) :
    Knot (move f d) t ↔ Knot f (t-d) := by
  unfold Knot SlopeChange move
  simp only [show ∀ h : ℝ, t-h-d = t-d-h from fun h => by ring,
    show ∀ h : ℝ, t+h-d = t-d+h from fun h => by ring]

theorem move_spline {f : Signal} (hf : Spline f) (d : ℝ) : Spline (move f d) := by
  refine ⟨hf.1.comp (continuous_id.sub continuous_const), fun t => ?_⟩
  obtain ⟨l,r,c,hc,h⟩ := hf.2 (t-d)
  refine ⟨l,r,c,hc,fun z hz hzc => ?_⟩
  unfold move
  rw [show t-z-d = t-d-z by ring, show t+z-d = t-d+z by ring]
  exact h z hz hzc

/-- There are no knots in a sufficiently short interval immediately left of a. -/
theorem left_gap {f : Signal} (hf : Spline f) (a : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, a-c < t → t < a → ¬ Knot f t := by
  obtain ⟨l,_,c,hc,h⟩ := hf.2 a
  refine ⟨c,hc,?_⟩
  rintro t ht ha ⟨p,q,hpq,r,hr,hk⟩
  let z := min r (min (t-(a-c)) (a-t))
  have hz : 0 < z := lt_min hr (lt_min (by linarith) (by linarith))
  have hzl : z ≤ t-(a-c) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hzr : z ≤ a-t := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨hp,hq⟩ := hk z hz.le (min_le_left _ _)
  have eq (x : ℝ) (hx : a-c ≤ x) (hxa : x ≤ a) : f x = f a - l*(a-x) := by
    simpa only [sub_sub_cancel] using (h (a-x) (by linarith) (by linarith)).1
  rw [eq (t-z) (by linarith) (by linarith), eq t ht.le ha.le] at hp
  rw [eq (t+z) (by linarith) (by linarith), eq t ht.le ha.le] at hq
  apply hpq
  exact mul_right_cancel₀ hz.ne' (by linarith only [hp,hq])

/-- For sufficiently small positive shifts, all new knots in [a,b]
come from old knots in [a,b). -/
theorem improve_cell {f : Signal} (hf : Spline f) {a b : ℝ}
    (h : Allowed f a b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), AtMostTwo (move f d) a b ∧
      ∀ x : ℝ, a ≤ x → x ≤ b → dist (move f d x) (f x) < ε := by
  obtain ⟨c,hc,gap⟩ := left_gap hf a
  have hu : UniformContinuousOn f (Set.Icc (a-1) b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.1.continuousOn
  obtain ⟨δ,hδ,hu'⟩ := uniformContinuousOn_iff.mp hu ε he
  have small {r : ℝ} (hr : 0 < r) : ∀ᶠ d in 𝓝[>] (0:ℝ), d < r :=
    nhdsWithin_le_nhds (Iio_mem_nhds hr)
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  filter_upwards [pos,small hc,small hδ,small zero_lt_one] with d hd hdc hdδ hd1
  constructor
  · intro u v w hu' huv hvw hwb ku kv kw
    rw [move_knot] at ku kv kw
    have hau : a ≤ u-d := by
      by_contra! hlt
      exact gap (u-d) (by linarith) hlt ku
    have heq := (h (u-d) (v-d) (w-d) hau (by linarith) (by linarith)
      (by linarith) ku kv kw).2
    linarith
  · intro x hax hxb
    apply hu' (x-d) ⟨by linarith, by linarith⟩ x ⟨by linarith, hxb⟩
    rwa [Real.dist_eq, show x-d-x = -d by ring, abs_neg, abs_of_pos hd]

/-- One translation works on every cell of any fixed finite grid. -/
theorem improve_grid (grid : Finset (ℝ × ℝ)) {f : Signal} (hf : Spline f)
    (h : ∀ ab ∈ grid, Allowed f ab.1 ab.2) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ Spline (move f d) ∧
      ∀ ab ∈ grid, AtMostTwo (move f d) ab.1 ab.2 ∧
        ∀ x : ℝ, ab.1 ≤ x → x ≤ ab.2 → dist (move f d x) (f x) < ε := by
  have all : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ ab ∈ grid, AtMostTwo (move f d) ab.1 ab.2 ∧
      ∀ x : ℝ, ab.1 ≤ x → x ≤ ab.2 → dist (move f d x) (f x) < ε :=
    (grid.eventually_all).mpr (fun ab hab => improve_cell hf (h ab hab) he)
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  have lt : ∀ᶠ d in 𝓝[>] (0:ℝ), d < ε := nhdsWithin_le_nhds (Iio_mem_nhds he)
  obtain ⟨d,hpos,hlt,hall⟩ := (pos.and (lt.and all)).exists
  exact ⟨d,hpos,hlt,move_spline hf d,hall⟩

/-- The score g is the prediction after any inner limits have been taken.
Only the outer error must tend to zero. The translation can vary with its
outer index but is independent of test input and all inner indices. -/
theorem improve_family {ι : Type*} {L : Filter ι} (grid : Finset (ℝ × ℝ))
    (F g : ι → Signal) (ε : ι → ℝ) (he : ∀ i, 0 < ε i) (h0 : Tendsto ε L (𝓝 0))
    (hf : ∀ i, Spline (F i)) (h : ∀ i, ∀ ab ∈ grid, Allowed (F i) ab.1 ab.2)
    (herr : ∀ ab ∈ grid, ∀ x : ℝ, ab.1 ≤ x → x ≤ ab.2 →
      Tendsto (fun i => dist (F i x) (g i x)) L (𝓝 0)) :
    ∃ G : ι → Signal, (∀ i, Spline (G i)) ∧
      (∀ i, ∀ ab ∈ grid, AtMostTwo (G i) ab.1 ab.2) ∧
      (∀ ab ∈ grid, ∀ x : ℝ, ab.1 ≤ x → x ≤ ab.2 →
        Tendsto (fun i => dist (G i x) (g i x)) L (𝓝 0)) := by
  choose d _ _ hs hG using (fun i => improve_grid grid (hf i) (h i) (he i))
  refine ⟨fun i => move (F i) (d i), hs, fun i ab hab => (hG i ab hab).1, ?_⟩
  intro ab hab x ha hb
  have hl := h0.add (herr ab hab x ha hb)
  rw [zero_add] at hl
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hl
  exact (dist_triangle _ (F i x) _).trans
    (add_le_add_right ((hG i ab hab).2 x ha hb).le _)

/-! ## Quantifier check at positive temperature

The imported theorem constructs a family of global minimizers. Here we
separately prove that selecting any global minimizers in the same class
leads to the same prediction. The argument uses strictness of the
entropy inequality, including competitors that vanish on sets. -/

open Real MeasureTheory

theorem strict_entropy {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hne : t ≠ r) :
    (t-r) * (log r + 1) < t * log t - r * log r := by
  rcases ht.eq_or_lt with hz | hp
  · subst t
    linarith
  have ha := log_lt_sub_one_of_pos (div_pos hr hp)
    (fun he => hne ((div_eq_one_iff_eq hp.ne').mp he).symm)
  rw [log_div hr.ne' hp.ne'] at ha
  have hm := mul_lt_mul_of_pos_right ha hp
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hm
  linarith only [hm]

theorem uniqueness_ae {s T : ℝ} {K : Feature} {ρ η : Density}
    (h : Gibbs s T K ρ) (hη : Minimizes s T K η) : η =ᶠ[ae volume] ρ := by
  obtain ⟨L,hL⟩ := h.law
  let f := output ρ K
  let D (p : Params) := grad s f (K p) (cost p)
  let R (p : Params) := T * (negEnt η p - negEnt ρ p) -
    ((L+T) * (η p - ρ p) - (η p * D p - ρ p * D p))
  have hs : ∀ p, η p ≠ ρ p → 0 < R p := by
    intro p ne
    have hu : D p + T * log (ρ p) = L := hL p
    unfold R negEnt
    rw [← hu]
    linarith only [mul_lt_mul_of_pos_left (strict_entropy (h.pos p) (hη.1.nn p) ne) h.temp]
  have hn : 0 ≤ R := by
    intro p
    change 0 ≤ R p
    by_cases he : η p = ρ p
    · simp [R,negEnt,he]
    · exact (hs p he).le
  have hi := mean_grad_integrable s hη.1.integrable hη.1.energy f
  have hj := h.mean_grad f
  have hm := (hη.1.int.sub' h.int).const_mul (L+T)
  have hg := hi.1.sub' hj.1
  have ht := (hη.1.ent.sub' h.admissible.ent).const_mul T
  have hR : Integrable R := ht.sub' (hm.sub' hg)
  have hz : (∫ p, R p) = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    unfold R D
    rw [integral_sub ht (hm.sub' hg), integral_const_mul, integral_sub hη.1.ent h.admissible.ent,
      integral_sub hm hg, integral_const_mul, integral_sub hη.1.int h.int, hη.1.mass, h.mass,
      sub_self, mul_zero, integral_sub hi.1 hj.1, hi.2, hj.2]
    have hm' := hη.2 ρ h.admissible
    unfold freeEnergy at hm'
    have ho := first_order s f (output η K) (moment ρ) (moment η)
    unfold f at ho ⊢
    linarith only [hm',ho]
  have hae := (integral_eq_zero_iff_of_nonneg hn hR).mp hz
  filter_upwards [hae] with p hp
  by_contra he
  exact (hs p he).ne' hp

theorem any_prediction {s T : ℝ} {K : Feature} {ρ η : Density}
    (h : Gibbs s T K ρ) (hη : Minimizes s T K η) : output η K = output ρ K := by
  funext x
  apply integral_congr_ae
  filter_upwards [uniqueness_ae h hη] with p hp
  simp only [weighted, hp]

/-- Every selection of global minimizers of the displayed free energies
has the prescribed iterated limit. Existence is asserted separately in
the original theorem, so the hypotheses are satisfiable. -/
theorem all_choices {s : ℝ} (hs : 0 < s) {ρ : ℕ → ℕ → Density} {η : ℕ → Density}
    (hρ : ∀ n k, Minimizes s (temp n) (smoothWitness (n,k)).neuron (ρ n k))
    (hη : ∀ n, Minimizes s (temp n) (witness n).neuron (η n)) :
    (∀ n x, Tendsto (fun k => output (ρ n k) (smoothWitness (n,k)).neuron x)
      atTop (𝓝 (output (η n) (witness n).neuron x))) ∧
    (∀ x, Tendsto (fun n => output (η n) (witness n).neuron x) atTop (𝓝 (target x))) := by
  obtain ⟨r,e,hr,he,hin,hout,_⟩ := iterated_three_knots hs
  have pr (n k : ℕ) := any_prediction (hr n k).1 (hρ n k)
  have pe (n : ℕ) := any_prediction (he n).1 (hη n)
  constructor
  · intro n x
    simp only [pr, pe]
    exact hin n x
  · intro x
    simp only [pe]
    exact hout x

/-- This property is about a fixed limit. It is compatible with improve_family. -/
theorem limit_requires_three : ¬ AtMostTwo target (-12/5) (3/4) := by
  intro h
  exact h (-12/5) (5/12) (3/4) le_rfl (by norm_num) (by norm_num) le_rfl
    ((knot_iff _).2 (Or.inl rfl)) ((knot_iff _).2 (Or.inr (Or.inl rfl)))
    ((knot_iff _).2 (Or.inr (Or.inr rfl)))

/-! ## A single test of both quantifiers on the original four inputs -/

theorem target_spline : Spline target := by
  constructor
  · unfold target phi relu
    fun_prop
  intro t
  by_cases hk : Knot target t
  · obtain ⟨l,r,_,d,hd,h⟩ := hk
    exact ⟨l,r,d,hd,h⟩
  rw [knot_iff] at hk
  push_neg at hk
  rcases lt_or_gt_of_ne hk.1 with h₁ | h₁
  · refine ⟨-9/65,-9/65,-12/5-t,by linarith,?_⟩
    intro z hz hzt
    rw [piece₀ (t-z) (by linarith), piece₀ t h₁.le, piece₀ (t+z) (by linarith)]
    constructor <;> ring
  rcases lt_or_gt_of_ne hk.2.1 with h₂ | h₂
  · refine ⟨-4/15,-4/15,min (t-(-12/5)) (5/12-t),lt_min (by linarith) (by linarith),?_⟩
    intro z hz hzt
    obtain ⟨_,_⟩ := le_min_iff.mp hzt
    rw [piece₁ (t-z) (by linarith) (by linarith), piece₁ t h₁.le h₂.le,
      piece₁ (t+z) (by linarith) (by linarith)]
    constructor <;> ring
  rcases lt_or_gt_of_ne hk.2.2 with h₃ | h₃
  · refine ⟨8/195,8/195,min (t-5/12) (3/4-t),lt_min (by linarith) (by linarith),?_⟩
    intro z hz hzt
    obtain ⟨_,_⟩ := le_min_iff.mp hzt
    rw [piece₂ (t-z) (by linarith) (by linarith), piece₂ t h₂.le h₃.le,
      piece₂ (t+z) (by linarith) (by linarith)]
    constructor <;> ring
  · refine ⟨4/13,4/13,t-3/4,by linarith,?_⟩
    intro z hz hzt
    rw [piece₃ (t-z) (by linarith), piece₃ t h₃.le, piece₃ (t+z) (by linarith)]
    constructor <;> ring

def cells (B : ℝ) : Finset (ℝ × ℝ) :=
  {(-B,-4), (-4,-12/5), (-12/5,3/4), (3/4,2), (2,B)}

theorem target_allowed (B : ℝ) : ∀ ab ∈ cells B, Allowed target ab.1 ab.2 := by
  intro ab hab u v w hau huv hvw hwb ku kv kw
  rw [knot_iff] at ku kv kw
  have he : u = -12/5 ∧ w = 3/4 := by
    rcases ku with rfl|rfl|rfl <;> rcases kv with rfl|rfl|rfl <;>
      rcases kw with rfl|rfl|rfl <;> norm_num at huv hvw ⊢
  simp only [cells, Finset.mem_insert, Finset.mem_singleton] at hab
  rcases hab with rfl|rfl|rfl|rfl|rfl <;> dsimp at hau hwb ⊢ <;> constructor <;>
    linarith [he.1,he.2]

/-- On all five cells the same predictions have two-knot approximants,
yet the fixed limit fails the two-knot bound on the central closed cell. -/
theorem coexist (B : ℝ) {g : ℕ → Signal}
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (target x))) :
    (¬ AtMostTwo target (-12/5) (3/4)) ∧
    ∃ G : ℕ → Signal, (∀ n, Spline (G n)) ∧
      (∀ n, ∀ ab ∈ cells B, AtMostTwo (G n) ab.1 ab.2) ∧
      (∀ ab ∈ cells B, ∀ x : ℝ, ab.1 ≤ x → x ≤ ab.2 →
        Tendsto (fun n => dist (G n x) (g n x)) atTop (𝓝 0)) := by
  refine ⟨limit_requires_three, improve_family (cells B) (fun _ => target) g temp temp_pos
    temp_top (fun _ => target_spline) (fun _ => target_allowed B) ?_⟩
  intro _ _ x _ _
  simpa only [dist_self] using (tendsto_const_nhds (x := target x)).dist (hg x)

/-- Keep the inner index separate. An inner limit of the predictions
implies an inner limit of every distance to a fixed approximant. -/
theorem inner_distance {α : Type*} {l : Filter α} {u : α → ℝ} {a : ℝ}
    (h : Tendsto u l (𝓝 a)) (z : ℝ) :
    Tendsto (fun k => dist z (u k)) l (𝓝 (dist z a)) :=
  tendsto_const_nhds.dist h

/-- Instantiation at the formal Gibbs predictors with their own inner limit,
including the exact quantifier order for the approximating family. -/
theorem same_experiment (B : ℝ) (s : ℝ) (hs : 0 < s) :
    (¬ AtMostTwo target (-12/5) (3/4)) ∧
    ∃ (ρ : ℕ → ℕ → Density) (η : ℕ → Density) (G : ℕ → Signal),
      (∀ n k, Minimizes s (temp n) (smoothWitness (n,k)).neuron (ρ n k)) ∧
      (∀ n, Minimizes s (temp n) (witness n).neuron (η n)) ∧
      (∀ n x, Tendsto (fun k => output (ρ n k) (smoothWitness (n,k)).neuron x)
        atTop (𝓝 (output (η n) (witness n).neuron x))) ∧
      (∀ x, Tendsto (fun n => output (η n) (witness n).neuron x) atTop (𝓝 (target x))) ∧
      (∀ n, Spline (G n)) ∧ (∀ n, ∀ ab ∈ cells B, AtMostTwo (G n) ab.1 ab.2) ∧
      (∀ n x, Tendsto (fun k => dist (G n x) (output (ρ n k) (smoothWitness (n,k)).neuron x))
        atTop (𝓝 (dist (G n x) (output (η n) (witness n).neuron x)))) ∧
      (∀ ab ∈ cells B, ∀ x : ℝ, ab.1 ≤ x → x ≤ ab.2 →
        Tendsto (fun n => dist (G n x) (output (η n) (witness n).neuron x)) atTop (𝓝 0)) := by
  obtain ⟨ρ,η,hρ,hη,hi,ho,_⟩ := iterated_three_knots hs
  obtain ⟨ht,G,hg,hc,hout⟩ := coexist B (g := fun n => output (η n) (witness n).neuron) ho
  exact ⟨ht,ρ,η,G,fun n k => (hρ n k).2,fun n => (hη n).2,hi,ho,hg,hc,
    fun n x => inner_distance (hi n x) (G n x), hout⟩

end KnotAudit
end

#print axioms KnotAudit.exact_labels
#print axioms KnotAudit.improve_grid
#print axioms KnotAudit.improve_family
#print axioms KnotAudit.uniqueness_ae
#print axioms KnotAudit.all_choices
#print axioms KnotAudit.limit_requires_three

#print axioms KnotAudit.target_spline
#print axioms KnotAudit.same_experiment
