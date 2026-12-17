import Mathlib
import Proofs.nonarchimedean_matrix_bounds
import Proofs.valuation_proximity_bound
import Proofs.valuation_ball_properties

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] (v : Val K)

theorem valuation_natural_le_one_weight_decomposition_proximity (a : ℕ) : v.ν (a : K) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) v.le_add_dup

theorem valuation_integer_le_one_weight_decomposition_proximity (a : ℤ) : v.ν (a : K) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simp only [Int.cast_natCast]; exact valuation_natural_le_one_weight_decomposition_proximity v m
  · simp only [Int.cast_neg, Int.cast_natCast, AbsoluteValue.map_neg]; exact valuation_natural_le_one_weight_decomposition_proximity v m

theorem det_base_change (L : structure_alt_jac n) : (transpose_relation L K).det = (((transpose_relation L ℤ).det : ℤ) : K) := (Int.cast_det (transpose_relation L ℤ)).symm

theorem bound_at_least_one_weight_decomposition_proximity {c : ℕ} {b : ℝ} (h : base_change_data L v c b) : 1 ≤ b := by
  have h1 := h.2
  have h2 : v.ν ((2 * c).factorial * (transpose_relation L K).det) ≤ 1 := by
    rw [det_base_change]; exact_mod_cast valuation_integer_le_one_weight_decomposition_proximity v (((2 * c).factorial : ℤ) * (transpose_relation L ℤ).det)
  have h3 := v.ν.nonneg ((2 * c).factorial * (transpose_relation L K).det)
  rcases le_or_gt b 0 with hb | hb
  · nlinarith
  · nlinarith

theorem valuation_factorial_divisor_bound {c : ℕ} {b : ℝ} (h : base_change_data L v c b) {a : ℕ} (ha : a ∣ (2 * c).factorial) : v.ν ((a : K)⁻¹) ≤ b := by
  obtain ⟨q, hq⟩ := ha
  have h1 := h.2
  rw [hq, det_base_change, Nat.cast_mul, map_mul, map_mul] at h1
  have e1 := valuation_natural_le_one_weight_decomposition_proximity v (K := K) q
  have e2 := valuation_integer_le_one_weight_decomposition_proximity v (K := K) (transpose_relation L ℤ).det
  have p0 := v.ν.nonneg (a : K)
  have p1 := v.ν.nonneg (q : K)
  have p2 := v.ν.nonneg (((transpose_relation L ℤ).det : ℤ) : K)
  have hb := bound_at_least_one_weight_decomposition_proximity L v h
  have imaginary_part_inequality : 1 ≤ b * v.ν (a : K) := by
    calc 1 ≤ b * (v.ν (a : K) * v.ν (q : K) * v.ν (((transpose_relation L ℤ).det : ℤ) : K)) := h1
      _ ≤ b * (v.ν (a : K) * 1 * 1) := by gcongr
      _ = b * v.ν (a : K) := by ring
  have hpos : 0 < v.ν (a : K) := by
    rcases p0.lt_or_eq with p | p
    · exact p
    · rw [← p] at imaginary_part_inequality; simp at imaginary_part_inequality; linarith
  rw [map_inv₀, inv_le_iff_one_le_mul₀ hpos]
  linarith [mul_comm b (v.ν (a : K))]

theorem valuation_factorial_bound_weight_decomposition_proximity {c : ℕ} {b : ℝ} (h : base_change_data L v c b) {i : ℕ} (hi : i ≤ 2 * c) : v.ν ((i.factorial : K)⁻¹) ≤ b :=
  valuation_factorial_divisor_bound L v h (Nat.factorial_dvd_factorial hi)

theorem valuation_integer_inverse_bound {c : ℕ} {b : ℝ} (h : base_change_data L v c b) {j : ℤ} (h0 : j ≠ 0) (hj : |j| ≤ c) : v.ν ((j : K)⁻¹) ≤ b := by
  have e0 : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  have hd : j.natAbs ∣ (2 * c).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 h0) (by omega)
  have := valuation_factorial_divisor_bound L v h hd
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using this
  · simpa [inv_neg, AbsoluteValue.map_neg] using this
end

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K]

theorem scalar_mul_matrix_vec_compat (a : K) (M : sq_matrix n K) (x : vec_2 n K) : (a • M) *ᵥ x = a • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem weight_space_eigenvalue_characterization {H y : vec_2 n K} {i : ℤ} : y ∈ wt L H i ↔ ad L K H *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem wt_mul_vec_mem_wt {H x y : vec_2 n K} {i j : ℤ} (hx : x ∈ wt L H i) (hy : y ∈ wt L H j) :
    ad L K x *ᵥ y ∈ wt L H (i + j) := by
  rw [weight_space_eigenvalue_characterization] at *
  rw [almost_complex_lattice_automorphic.L.twisted_discriminant (L := L), hx, hy, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, scalar_mul_matrix_vec_compat, mulVec_smul, ← add_smul]
  push_cast; rfl

theorem lo_monotone (H : vec_2 n K) {i j : ℤ} (h : i ≤ j) : lo L H i ≤ lo L H j :=
  iSup₂_mono' fun k hk => ⟨k, hk.trans h, le_rfl⟩

theorem wt_le_lo (H : vec_2 n K) (i : ℤ) : wt L H i ≤ lo L H i := le_iSup₂_of_le i le_rfl le_rfl

def ad_mul_vec_linear_map (y : vec_2 n K) : vec_2 n K →ₗ[K] vec_2 n K where
  toFun x := ad L K x *ᵥ y
  map_add' a b := by simp [almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, add_mulVec]
  map_smul' a b := by simp [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, scalar_mul_matrix_vec_compat]

theorem lo_mul_vec_mem_lo {H x y : vec_2 n K} {i j : ℤ} (hx : x ∈ lo L H i) (hy : y ∈ lo L H j) :
    ad L K x *ᵥ y ∈ lo L H (i + j) := by
  have key : ∀ k ≤ i, ∀ x ∈ wt L H k, ad L K x *ᵥ y ∈ lo L H (i + j) := by
    intro k hk x hx
    have : lo L H j ≤ (lo L H (i + j)).comap ((ad L K x).mulVecLin) := by
      refine iSup₂_le fun l hl => ?_
      intro z hz
      exact lo_monotone L H (by omega : k + l ≤ i + j) (wt_le_lo L H _ (wt_mul_vec_mem_wt L hx hz))
    exact this hy
  have : lo L H i ≤ (lo L H (i + j)).comap (ad_mul_vec_linear_map L y) := iSup₂_le fun k hk z hz => key k hk z hz
  exact this hx

theorem wt_neg_index (H : vec_2 n K) (i : ℤ) : wt L (-H) i = wt L H (-i) := by
  ext y
  rw [weight_space_eigenvalue_characterization, weight_space_eigenvalue_characterization, almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, Matrix.neg_mulVec, Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

theorem bounded_by_neg {c : ℕ} {H : vec_2 n K} (h : bounded_representation_data L c H) : bounded_representation_data L c (-H) := by
  refine eq_top_iff.2 (h.symm.le.trans (iSup₂_le fun i hi => ?_))
  have : wt L H i = wt L (-H) (-i) := by rw [wt_neg_index, neg_neg]
  rw [this]
  exact le_iSup₂_of_le (-i) (by simp only [Set.mem_Icc] at hi ⊢; omega) le_rfl

theorem mul_vec_ext {A B : sq_matrix n K} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

variable [CharZero K]

theorem wt_iSupIndep (H : vec_2 n K) : iSupIndep (wt L H) :=
  (Module.End.eigenspaces_iSupIndep (ad L K H).mulVecLin).comp Int.cast_injective

theorem wt_lo_trivial_intersection {H x : vec_2 n K} {i : ℤ} (h1 : x ∈ wt L H i) (h2 : x ∈ lo L H (i - 1)) : x = 0 := by
  have d := (wt_iSupIndep L H).disjoint_biSup (x := i) (y := {j | j ≤ i - 1}) (by simp)
  exact (Submodule.disjoint_def.1 d) x h1 h2

theorem wt_outside_bounded_trivial {c : ℕ} {H : vec_2 n K} (hz : bounded_representation_data L c H) {k : ℤ} (hk : k ∉ Set.Icc (-c : ℤ) c) : wt L H k = ⊥ := by
  have d := (wt_iSupIndep L H).disjoint_biSup hk
  rw [show (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L H i) = ⊤ from hz, disjoint_top] at d
  exact d

theorem lo_below_bounded_trivial {c : ℕ} {H : vec_2 n K} (hz : bounded_representation_data L c H) {j : ℤ} (hj : j < -c) : lo L H j = ⊥ := by
  refine eq_bot_iff.2 (iSup₂_le fun k hk => ?_)
  rw [wt_outside_bounded_trivial L hz (by simp only [Set.mem_Icc]; omega)]

theorem lo_at_bound_top {c : ℕ} {H : vec_2 n K} (hz : bounded_representation_data L c H) : lo L H c = ⊤ :=
  eq_top_iff.2 (hz.symm.le.trans (iSup₂_le fun i hi => le_iSup₂_of_le i hi.2 le_rfl))

theorem ad_pow_mul_vec_lo {H y : vec_2 n K} (hy : y ∈ lo L H (-1)) (k : ℕ) {x : vec_2 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l - k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := lo_mul_vec_mem_lo L hy ih
    convert this using 2; push_cast; ring

theorem ad_pow_nilpotent {c : ℕ} {H y : vec_2 n K} (hz : bounded_representation_data L c H) (hy : y ∈ lo L H (-1)) : ad L K y ^ (2 * c + 1) = 0 := by
  refine mul_vec_ext fun x => ?_
  have hx : x ∈ lo L H c := by rw [lo_at_bound_top L hz]; trivial
  have := ad_pow_mul_vec_lo L hy (2 * c + 1) hx
  rw [lo_below_bounded_trivial L hz (by push_cast; omega)] at this
  simpa using this
end

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem smul_mul_vec_commute (q : ℚ) (M : sq_matrix n K) (x : vec_2 n K) : (q • M) *ᵥ x = (q : K) • (M *ᵥ x) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.smul_def, mul_assoc]

theorem matrix_sum_mul_vec_distrib {ι : Type} (s : Finset ι) (M : ι → sq_matrix n K) (x : vec_2 n K) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

theorem exp_minus_one_nilpotent_series {A : sq_matrix n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) :
    IsNilpotent.exp A - 1 = ∑ i ∈ Finset.range (N - 1), ((i + 1).factorial : ℚ)⁻¹ • A ^ (i + 1) := by
  rw [IsNilpotent.exp_eq_sum hN]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, add_sub_cancel_right]

theorem exp_minus_one_maps_submodule {A : sq_matrix n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {W W' : Submodule K (vec_2 n K)}
    (hW : ∀ i : ℕ, ∀ x ∈ W, A ^ (i + 1) *ᵥ x ∈ W') {x : vec_2 n K} (hx : x ∈ W) : (IsNilpotent.exp A - 1) *ᵥ x ∈ W' := by
  rw [exp_minus_one_nilpotent_series hN h1, matrix_sum_mul_vec_distrib]
  exact Submodule.sum_mem _ fun i _ => by rw [smul_mul_vec_commute]; exact W'.smul_mem _ (hW i x hx)

omit [CharZero K] in
theorem matrix_val_monotone_radius {ι κ : Type} {A : Matrix ι κ K} {r s : ℝ} (h : lifting_condition_integrality_embedding_bounded v r A) (hs : r ≤ s) : lifting_condition_integrality_embedding_bounded v s A :=
  fun i j => (h i j).trans hs

omit [CharZero K] in
theorem vec_val_monotone_radius {ι : Type} {x : ι → K} {r s : ℝ} (h : OpSubgroupStructure v r x) (hs : r ≤ s) : OpSubgroupStructure v s x :=
  fun i => (h i).trans hs

omit [CharZero K] in
theorem matrix_power_val_bound {A : sq_matrix n K} {R : ℝ} (h : lifting_condition_integrality_embedding_bounded v R A) (h0 : 0 ≤ R) (i : ℕ) : lifting_condition_integrality_embedding_bounded v (R ^ i) (A ^ i) := by
  induction i with
  | zero => simpa using (identity_matrix_degree_zero : lifting_condition_integrality_embedding_bounded v 1 (1 : sq_matrix n K))
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h (pow_nonneg h0 i) h0

theorem exp_minus_one_val_bound_nilpotent {A : sq_matrix n K} {N : ℕ} (hN : A ^ N = 0) (h1 : 1 ≤ N) {R B b : ℝ} (hA : lifting_condition_integrality_embedding_bounded v R A) (h0 : 0 ≤ R)
    (h_subalgebra_le : R ≤ B) (hB : 1 ≤ B) (hb : 0 ≤ b) (hf : ∀ i, i < N → v.ν ((i.factorial : K)⁻¹) ≤ b) :
    lifting_condition_integrality_embedding_bounded v (b * B ^ N * R) (IsNilpotent.exp A - 1) := by
  rw [exp_minus_one_nilpotent_series hN h1]
  intro j k
  rw [Matrix.sum_apply]
  refine sum_bounded_by _ (mul_nonneg (mul_nonneg hb (pow_nonneg (by linarith) _)) h0) fun i hi => ?_
  have hi' : i + 1 < N := by simp at hi; omega
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  have e1 : v.ν (((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K)) ≤ b := by push_cast; exact hf _ hi'
  have e2 := matrix_power_val_bound v hA h0 (i + 1) j k
  have g_inverse_lipschitz : R ^ (i + 1) ≤ B ^ N * R := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h0 h_subalgebra_le i).trans (pow_le_pow_right₀ hB (by omega))) h0
  calc _ ≤ b * R ^ (i + 1) := mul_le_mul e1 e2 (v.ν.nonneg _) hb
    _ ≤ b * (B ^ N * R) := by gcongr
    _ = _ := by ring

omit [CharZero K] in
theorem ad_val_bound {y : vec_2 n K} {R : ℝ} (h : OpSubgroupStructure v R y) (h0 : 0 ≤ R) : lifting_condition_integrality_embedding_bounded v R (ad L K y) := by
  intro j k
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine sum_bounded_by _ h0 fun i _ => ?_
  rw [map_mul]
  calc _ ≤ R * 1 := mul_le_mul (h i) (valuation_integer_le_one_weight_decomposition_proximity v _) (v.ν.nonneg _) h0
    _ = R := mul_one R
end

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem ad_power_preserves_subalgebra {V : Submodule K (vec_2 n K)} (hV : Lie.Sub L V) {y : vec_2 n K} (hy : y ∈ V) (k : ℕ) {x : vec_2 n K}
    (hx : x ∈ V) : (ad L K y ^ k) *ᵥ x ∈ V := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hV y hy _ ih

theorem gl_action_decompose (g : GL (Fin n) K) (x : vec_2 n K) : g.1 *ᵥ x = x + (g.1 - 1) *ᵥ x := by
  rw [sub_mulVec, one_mulVec, add_sub_cancel]

theorem gl_action_preserves_submodule {c : ℕ} {V : Submodule K (vec_2 n K)} (hV : Lie.Sub L V) {H y : vec_2 n K} (hz : bounded_representation_data L c H)
    (hy : y ∈ V ⊓ lo L H (-1)) {g : GL (Fin n) K} (hg : root_system_parameters L y g) {x : vec_2 n K} (hx : x ∈ V) : g.1 *ᵥ x ∈ V := by
  rw [gl_action_decompose, hg.2]
  exact V.add_mem hx (exp_minus_one_maps_submodule (ad_pow_nilpotent L hz hy.2) (by omega) (fun i x hx => ad_power_preserves_subalgebra L hV hy.1 _ hx) hx)

theorem gl_action_decreases_lo_level {c : ℕ} {H y : vec_2 n K} (hz : bounded_representation_data L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : root_system_parameters L y g)
    {i : ℤ} {x : vec_2 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  rw [gl_action_decompose, add_sub_cancel_left, hg.2]
  refine exp_minus_one_maps_submodule (ad_pow_nilpotent L hz hy) (by omega) (W := lo L H i) (fun k x hx => ?_) hx
  exact lo_monotone L H (by push_cast; omega) (ad_pow_mul_vec_lo L hy (k + 1) hx)

theorem gl_action_preserves_lo_level {c : ℕ} {H y : vec_2 n K} (hz : bounded_representation_data L c H) (hy : y ∈ lo L H (-1)) {g : GL (Fin n) K} (hg : root_system_parameters L y g)
    {i : ℤ} {x : vec_2 n K} (hx : x ∈ lo L H i) : g.1 *ᵥ x ∈ lo L H i := by
  have := lo_monotone L H (by omega : i - 1 ≤ i) (gl_action_decreases_lo_level L hz hy hg hx)
  simpa using (lo L H i).add_mem hx this

theorem gl_inverse_association {y : vec_2 n K} {g : GL (Fin n) K} (hg : root_system_parameters L y g) : root_system_parameters L (-y) g⁻¹ := by
  have hn : IsNilpotent (ad L K (-y)) := by rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]; exact hg.1.neg
  refine ⟨hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [hg.2, almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, ← IsNilpotent.exp_add_of_commute (Commute.neg_right (Commute.refl _)) hg.1 hg.1.neg,
    add_neg_cancel, IsNilpotent.exp_zero]

variable (c : ℕ) (V : Submodule K (vec_2 n K)) (H : vec_2 n K)
def list_val_condition (r : ℝ) (s : List (GL (Fin n) K)) : Prop := ∀ g ∈ s, ∃ y ∈ V ⊓ lo L H (-1), OpSubgroupStructure v r y ∧ root_system_parameters L y g
variable {c V H}

theorem list_prod_gl_preserves_submodule (hV : Lie.Sub L V) (hz : bounded_representation_data L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : list_val_condition L v V H r s)
    {x : vec_2 n K} (hx : x ∈ V) : s.prod.1 *ᵥ x ∈ V := by
  induction s generalizing x with
  | nil => simpa using hx
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    exact gl_action_preserves_submodule L hV hz hy hg (ih (fun g' h' => hs g' (by simp [h'])) hx)

theorem prod_action_decreases_lo (hz : bounded_representation_data L c H) {r : ℝ} {s : List (GL (Fin n) K)} (hs : list_val_condition L v V H r s) {i : ℤ}
    {x : vec_2 n K} (hx : x ∈ lo L H i) : s.prod.1 *ᵥ x - x ∈ lo L H (i - 1) := by
  induction s with
  | nil => simp
  | cons g s ih =>
    obtain ⟨y, hy, -, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec]
    have e : g.1 *ᵥ (s.prod.1 *ᵥ x) - x = g.1 *ᵥ (s.prod.1 *ᵥ x - x) + (g.1 *ᵥ x - x) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact (lo L H (i - 1)).add_mem (gl_action_preserves_lo_level L hz hy.2 hg ih') (gl_action_decreases_lo_level L hz hy.2 hg hx)

theorem prod_in_group {r : ℝ} {s : List (GL (Fin n) K)} (hs : list_val_condition L v V H r s) : s.prod ∈ unipotent_radical_subgroup L K :=
  (unipotent_radical_subgroup L K).list_prod_mem fun g hg => Subgroup.subset_closure (by
    obtain ⟨y, -, -, e⟩ := hs g hg; exact ⟨y, e⟩)

theorem inverse_list_satisfies_condition {r : ℝ} {s : List (GL (Fin n) K)} (hs : list_val_condition L v V H r s) :
    list_val_condition L v V H r (s.map (·⁻¹)).reverse := by
  intro g hg
  simp only [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  obtain ⟨y, hy, hl, he⟩ := hs g' hg'
  refine ⟨-y, ⟨V.neg_mem hy.1, (lo L H (-1)).neg_mem hy.2⟩, fun i => ?_, gl_inverse_association L he⟩
  simpa [AbsoluteValue.map_neg] using hl i

theorem prod_minus_one_bounded (hz : bounded_representation_data L c H) {b r : ℝ} (h_theta_param : base_change_data L v c b) (h0 : 0 ≤ r) (hr : r ≤ b) {s : List (GL (Fin n) K)}
    (hs : list_val_condition L v V H r s) : lifting_condition_integrality_embedding_bounded v (b ^ ((2 * c + 3) * s.length) * r) (s.prod.1 - 1) := by
  have hb := bound_at_least_one_weight_decomposition_proximity L v h_theta_param
  induction s with
  | nil => intro i j; simpa using h0
  | cons g s ih =>
    obtain ⟨y, hy, hl, hg⟩ := hs g (by simp)
    have ih' := ih (fun g' h' => hs g' (by simp [h']))
    have e1 : lifting_condition_integrality_embedding_bounded v (b * b ^ (2 * c + 1) * r) (g.1 - 1) := by
      rw [hg.2]
      exact exp_minus_one_val_bound_nilpotent v (ad_pow_nilpotent L hz hy.2) (by omega) (ad_val_bound L v hl h0) h0 hr hb (by linarith)
        (fun i hi => valuation_factorial_bound_weight_decomposition_proximity L v h_theta_param (by omega))
    have e2 : lifting_condition_integrality_embedding_bounded v (b ^ (2 * c + 3)) g.1 := by
      have : g.1 = (g.1 - 1) + 1 := by abel
      rw [this]
      refine lifting_condition_integrality_embedding_bounded.add (matrix_val_monotone_radius v e1 ?_) (matrix_val_monotone_radius v identity_matrix_degree_zero ?_)
      · calc b * b ^ (2 * c + 1) * r ≤ b * b ^ (2 * c + 1) * b := by gcongr
          _ = b ^ (2 * c + 3) := by ring
      · exact one_le_pow₀ hb
    rw [List.prod_cons, Units.val_mul, List.length_cons]
    have e : g.1 * s.prod.1 - 1 = g.1 * (s.prod.1 - 1) + (g.1 - 1) := by noncomm_ring
    rw [e]
    have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
    refine lifting_condition_integrality_embedding_bounded.add (matrix_val_monotone_radius v (e2.mul ih' (by linarith [hp (2 * c + 3)]) (mul_nonneg (pow_nonneg (by linarith) _) h0)) ?_)
      (matrix_val_monotone_radius v e1 ?_)
    · apply le_of_eq; rw [show (2 * c + 3) * (s.length + 1) = (2 * c + 3) + (2 * c + 3) * s.length by ring, pow_add]; ring
    · rw [show b * b ^ (2 * c + 1) = b ^ (2 * c + 2) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by have := Nat.zero_le s.length; nlinarith)) h0

theorem fixed_element_is_trivial {c : ℕ} {H : vec_2 n K} (hz : bounded_representation_data L c H) {w : GL (Fin n) K} (hm : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L w.1) (hH : w.1 *ᵥ H = H)
    (hl : ∀ i x, x ∈ lo L H i → w.1 *ᵥ x - x ∈ lo L H (i - 1)) : w = 1 := by
  have key : ∀ i, wt L H i ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) := by
    intro i x hx
    have h1 : w.1 *ᵥ x ∈ wt L H i := by
      rw [weight_space_eigenvalue_characterization] at hx ⊢
      have := congrArg (· *ᵥ x) (hm H)
      simp only [← mulVec_mulVec, hH] at this
      rw [← this, hx, mulVec_smul]
    have h2 := wt_lo_trivial_intersection L ((wt L H i).sub_mem h1 hx) (hl i x (wt_le_lo L H i hx))
    simpa [sub_eq_zero] using h2
  have : (⊤ : Submodule K (vec_2 n K)) ≤ LinearMap.ker (w.1.mulVecLin - LinearMap.id) :=
    hz.symm.le.trans (iSup₂_le fun i _ => key i)
  refine Units.ext (mul_vec_ext fun x => ?_)
  have := this (Submodule.mem_top (x := x))
  simpa [sub_eq_zero] using this
end

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem ad_pow_shifts_lo {H y : vec_2 n K} {j : ℤ} (hy : y ∈ lo L H j) (k : ℕ) {x : vec_2 n K} {l : ℤ} (hx : x ∈ lo L H l) :
    (ad L K y ^ k) *ᵥ x ∈ lo L H (l + k * j) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have := lo_mul_vec_mem_lo L hy ih
    convert this using 2; push_cast; ring

theorem nilpotent_exp_minus_one {A : sq_matrix n K} {N : ℕ} (hN : A ^ N = 0) (h2 : 2 ≤ N) {x z : vec_2 n K} (h1 : A *ᵥ x = z)
    (hz : A *ᵥ z = 0) : (IsNilpotent.exp A - 1) *ᵥ x = z := by
  rw [exp_minus_one_nilpotent_series hN (by omega), matrix_sum_mul_vec_distrib]
  obtain ⟨M, hM⟩ : ∃ M, N - 1 = M + 1 := ⟨N - 2, by omega⟩
  rw [hM, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range M, (((i + 1 + 1).factorial : ℚ)⁻¹ • A ^ (i + 1 + 1)) *ᵥ x = 0 := by
    intro i _
    rw [smul_mul_vec_commute, pow_succ, ← mulVec_mulVec, h1, pow_succ, ← mulVec_mulVec, hz, mulVec_zero, smul_zero]
  rw [Finset.sum_eq_zero this, zero_add, smul_mul_vec_commute]
  simp [h1]

theorem projection_on_weight_space {H : vec_2 n K} {π : sq_matrix n K} {j : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L H i, (i ∈ ({j} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({j} : Set ℤ) → π *ᵥ y = 0))
    {e : vec_2 n K} (he : e ∈ lo L H j) : π *ᵥ e ∈ wt L H j ∧ e - π *ᵥ e ∈ lo L H (j - 1) := by
  let W : Submodule K (vec_2 n K) := (wt L H j).comap π.mulVecLin ⊓ (lo L H (j - 1)).comap (1 - π).mulVecLin
  have key : lo L H j ≤ W := by
    refine iSup₂_le fun l hl x hx => ?_
    simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec]
    rcases hl.lt_or_eq with hl | hl
    · rw [(hπ l x hx).2 (by simp; omega)]
      exact ⟨Submodule.zero_mem _, by simpa using lo_monotone L H (by omega) (wt_le_lo L H l hx)⟩
    · subst hl
      rw [(hπ l x hx).1 (Set.mem_singleton _)]; exact ⟨hx, by simp⟩
  have := key he
  simp only [W, Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec] at this
  exact this

theorem adjoin_preserves_submodule {V : Submodule K (vec_2 n K)} {A π : sq_matrix n K} (hA : ∀ x ∈ V, A *ᵥ x ∈ V)
    (hπ : π ∈ Algebra.adjoin ℚ {A}) {x : vec_2 n K} (hx : x ∈ V) : π *ᵥ x ∈ V := by
  induction hπ using Algebra.adjoin_induction generalizing x with
  | mem a ha => rw [Set.mem_singleton_iff.1 ha]; exact hA x hx
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, smul_mul_vec_commute, one_mulVec]; exact V.smul_mem _ hx
  | add a b _ _ iha ihb => rw [add_mulVec]; exact V.add_mem (iha hx) (ihb hx)
  | mul a b _ _ iha ihb => rw [← mulVec_mulVec]; exact iha (ihb hx)

omit [CharZero K] in
theorem bound_neg_weight_decomposition_proximity {x : vec_2 n K} {r : ℝ} (h : OpSubgroupStructure v r x) : OpSubgroupStructure v r (-x) := fun i => by
  simpa [AbsoluteValue.map_neg] using h i

omit [CharZero K] in
theorem bound_sub_weight_decomposition_proximity {x y : vec_2 n K} {r : ℝ} (hx : OpSubgroupStructure v r x) (hy : OpSubgroupStructure v r y) : OpSubgroupStructure v r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (bound_neg_weight_decomposition_proximity v hy)

omit [CharZero K] in
theorem bound_scalar_mul {a : K} {x : vec_2 n K} {s r : ℝ} (ha : v.ν a ≤ s) (h : OpSubgroupStructure v r x) (hs : 0 ≤ s) :
    OpSubgroupStructure v (s * r) (a • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_mul ha (h i) (v.ν.nonneg _) hs

theorem condition_monotone_in_r {V : Submodule K (vec_2 n K)} {H : vec_2 n K} {r r' : ℝ} {s : List (GL (Fin n) K)}
    (hs : list_val_condition L v V H r s) (h : r ≤ r') : list_val_condition L v V H r' s := fun g hg => by
  obtain ⟨y, hy, hl, he⟩ := hs g hg; exact ⟨y, hy, vec_val_monotone_radius v hl h, he⟩

def step_bound_formula (c shifted_distance_log_sum_bound d : ℕ) : ℕ := 3 + (2 + shifted_distance_log_sum_bound + d) * (2 * c + 1) + shifted_distance_log_sum_bound + 2 * d
def iterate_from_step_bound (c shifted_distance_log_sum_bound k : ℕ) : ℕ := (step_bound_formula c shifted_distance_log_sum_bound)^[k] 0
end

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem main_construction_theorem_weight_decomposition_proximity {c shifted_distance_log_sum_bound : ℕ} {b r : ℝ} (h_theta_param : base_change_data L v c b) {V : Submodule K (vec_2 n K)} (hV : Lie.Sub L V)
    {h : vec_2 n K} (hz : bounded_representation_data L c (-h)) (special_repr_impl : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V)
    (holo_deriv_eq : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K (-h)}, lifting_condition_integrality_embedding_bounded v (b ^ shifted_distance_log_sum_bound) π ∧
      ∀ i, ∀ y ∈ wt L (-h) i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (h0 : 0 ≤ r) (hr : r ≤ b) {m : vec_2 n K} (hm : m ∈ V ⊓ lo L (-h) (-1)) (h_m_le_n_2 : OpSubgroupStructure v r m) :
    ∃ s : List (GL (Fin n) K), s.length = c ∧ list_val_condition L v V (-h) (b ^ (1 + shifted_distance_log_sum_bound + iterate_from_step_bound c shifted_distance_log_sum_bound c) * r) s ∧
      s.prod.1 *ᵥ h = h + m := by
  have hb := bound_at_least_one_weight_decomposition_proximity L v h_theta_param
  have hc : 2 ≤ c := by have := h_theta_param.1; omega
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hF : ∀ d, d ≤ step_bound_formula c shifted_distance_log_sum_bound d := fun d => by unfold step_bound_formula; omega
  have hDs : ∀ k, iterate_from_step_bound c shifted_distance_log_sum_bound (k + 1) = step_bound_formula c shifted_distance_log_sum_bound (iterate_from_step_bound c shifted_distance_log_sum_bound k) := fun k => by
    simp only [iterate_from_step_bound, Function.iterate_succ_apply']
  have h_sum_le_height : ∀ k ≤ c, iterate_from_step_bound c shifted_distance_log_sum_bound k ≤ iterate_from_step_bound c shifted_distance_log_sum_bound c := fun k hk =>
    (monotone_nat_of_le_succ fun k => by rw [hDs]; exact hF _) hk
  have inv : ∀ k, k ≤ c → ∃ s : List (GL (Fin n) K), ∃ e, s.length = k ∧
      list_val_condition L v V (-h) (b ^ (1 + shifted_distance_log_sum_bound + iterate_from_step_bound c shifted_distance_log_sum_bound c) * r) s ∧ e ∈ V ∧ e ∈ lo L (-h) (-(k : ℤ) - 1) ∧
      OpSubgroupStructure v (b ^ iterate_from_step_bound c shifted_distance_log_sum_bound k * r) e ∧ s.prod.1 *ᵥ h = h + m - e := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], m, rfl, fun g hg => by simp at hg, hm.1, by simpa using hm.2, by simpa [iterate_from_step_bound] using h_m_le_n_2, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, e, hs1, pfaffian_as_determinant_of_submatrix, he1, e2_intertwining, h_ratio_bound_4, h_component_weight_3⟩ := ih (by omega)
      set j : ℤ := -(k : ℤ) - 1 with hj
      obtain ⟨π, h_level_bound, h_sum_eq_8, h_pi_cond⟩ := holo_deriv_eq {j}
      have h_selector_def : π *ᵥ e ∈ V := adjoin_preserves_submodule special_repr_impl h_level_bound he1
      obtain ⟨h_submodule_pow_le, intertwining_structured_decomposition_partition_3⟩ := projection_on_weight_space L h_pi_cond e2_intertwining
      have ring_equiv_mul_div_identity : OpSubgroupStructure v (b ^ shifted_distance_log_sum_bound * (b ^ iterate_from_step_bound c shifted_distance_log_sum_bound k * r)) (π *ᵥ e) :=
        h_sum_eq_8.fin_enum_to_poly_ring h_ratio_bound_4 (hp0 _) (mul_nonneg (hp0 _) h0)
      have hj0 : j ≠ 0 := by omega
      have term_nwvnek : v.ν ((j : K)⁻¹) ≤ b := valuation_integer_inverse_bound L v h_theta_param hj0 (abs_le.2 ⟨by omega, by omega⟩)
      set p := π *ᵥ e with poly_map_exists
      set y : vec_2 n K := (j : K)⁻¹ • p with h_y_def_2
      have j_not_in_k : (j : K) ≠ 0 := Int.cast_ne_zero.2 hj0
      have h_im_le_flatness : (j : K) • y = p := by rw [h_y_def_2, smul_smul, mul_inv_cancel₀ j_not_in_k, one_smul]
      have hyw : y ∈ wt L (-h) j := (wt L (-h) j).smul_mem _ h_submodule_pow_le
      have hyv : y ∈ V := V.smul_mem _ h_selector_def
      have opaque_theorem_in_namespace_Y : y ∈ lo L (-h) (-1) := lo_monotone L (-h) (by omega) (wt_le_lo L (-h) j hyw)
      set hat_map_def := iterate_from_step_bound c shifted_distance_log_sum_bound k
      set decompose_with_kernel : ℝ := b ^ (1 + shifted_distance_log_sum_bound + hat_map_def) * r with r_eq_aeval_ratio
      have hensel_lift_result : OpSubgroupStructure v decompose_with_kernel y := by
        have := bound_scalar_mul v term_nwvnek ring_equiv_mul_div_identity (by linarith)
        refine vec_val_monotone_radius v this (le_of_eq ?_)
        rw [r_eq_aeval_ratio, pow_add, pow_add, pow_one]; ring
      have hN := ad_pow_nilpotent L hz opaque_theorem_in_namespace_Y
      let g : GL (Fin n) K := (IsNilpotent.isUnit_exp ⟨2 * c + 1, hN⟩).unit
      have hg : root_system_parameters L y g := ⟨⟨2 * c + 1, hN⟩, IsUnit.unit_spec _⟩
      have hyh : ad L K y *ᵥ h = p := by
        rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, ← Matrix.neg_mulVec, ← almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, (weight_space_eigenvalue_characterization L).1 hyw, h_im_le_flatness]
      have hyp : ad L K y *ᵥ p = 0 := by rw [← h_im_le_flatness, mulVec_smul, almost_complex_lattice_automorphic.L.ad_self_zero, smul_zero]
      have hgh : (g.1 - 1) *ᵥ h = p := by rw [hg.2]; exact nilpotent_exp_minus_one hN (by omega) hyh hyp
      have mem_map_witness : m - e ∈ lo L (-h) (-1) :=
        (lo L (-h) (-1)).sub_mem hm.2 (lo_monotone L (-h) (by omega) e2_intertwining)
      have hX : (g.1 - 1) *ᵥ (m - e) ∈ lo L (-h) (j - 1) := by
        rw [hg.2]
        refine exp_minus_one_maps_submodule hN (by omega) (W := lo L (-h) (-1)) (fun i x hx => ?_) mem_map_witness
        refine lo_monotone L (-h) ?_ (ad_pow_shifts_lo L (wt_le_lo L (-h) j hyw) (i + 1) hx)
        push_cast
        have : (0 : ℤ) ≤ i := by positivity
        nlinarith
      have maps_to_approx : (g.1 - 1) *ᵥ (m - e) ∈ V := by
        rw [sub_mulVec, one_mulVec]
        have h_lub_bound : m - e ∈ V := V.sub_mem hm.1 he1
        exact V.sub_mem (gl_action_preserves_submodule L hV hz ⟨hyv, opaque_theorem_in_namespace_Y⟩ hg h_lub_bound) h_lub_bound
      set B : ℝ := b ^ (2 + shifted_distance_log_sum_bound + hat_map_def) with hB
      have h_subalgebra_le : decompose_with_kernel ≤ B := by
        rw [r_eq_aeval_ratio, hB, show 2 + shifted_distance_log_sum_bound + hat_map_def = (1 + shifted_distance_log_sum_bound + hat_map_def) + 1 by ring, pow_succ]
        exact mul_le_mul_of_nonneg_left (by linarith) (hp0 _)
      have hgb : lifting_condition_integrality_embedding_bounded v (b * B ^ (2 * c + 1) * decompose_with_kernel) (g.1 - 1) := by
        rw [hg.2]
        exact exp_minus_one_val_bound_nilpotent v hN (by omega) (ad_val_bound L v hensel_lift_result (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
          h_subalgebra_le (hp _) (by linarith) (fun i hi => valuation_factorial_bound_weight_decomposition_proximity L v h_theta_param (by omega))
      have growth_params_scaled : OpSubgroupStructure v (b ^ hat_map_def * r) (m - e) :=
        bound_sub_weight_decomposition_proximity v (vec_val_monotone_radius v h_m_le_n_2 (by nlinarith [hp hat_map_def])) h_ratio_bound_4
      have h_witness_72 := hgb.fin_enum_to_poly_ring growth_params_scaled (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _))
        (mul_nonneg (hp0 _) h0)) (mul_nonneg (hp0 _) h0)
      set F := step_bound_formula c shifted_distance_log_sum_bound hat_map_def with h_theta_zero_linear
      have bound_iterated : b ^ hat_map_def * r ≤ b ^ F * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (hF _)) h0
      have k_leq_R_bound : b ^ shifted_distance_log_sum_bound * (b ^ hat_map_def * r) ≤ b ^ F * r := by
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by rw [h_theta_zero_linear]; unfold step_bound_formula; omega)) h0
      have card_le_two_pow_T : b * B ^ (2 * c + 1) * decompose_with_kernel * (b ^ hat_map_def * r) ≤ b ^ F * r := by
        have : b * B ^ (2 * c + 1) * decompose_with_kernel * (b ^ hat_map_def * r) ≤ b * B ^ (2 * c + 1) * decompose_with_kernel * (b ^ hat_map_def * b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (hp0 _))
            (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by rw [hB]; exact hp0 _) _)) (mul_nonneg (hp0 _) h0))
        refine this.trans (le_of_eq ?_)
        rw [hB, r_eq_aeval_ratio, h_theta_zero_linear]; unfold step_bound_formula
        rw [← pow_mul]
        ring
      refine ⟨g :: s, e - p - (g.1 - 1) *ᵥ (m - e), by simp [hs1], ?_, ?_, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact ⟨y, ⟨hyv, opaque_theorem_in_namespace_Y⟩, vec_val_monotone_radius v hensel_lift_result (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hb (by have := h_sum_le_height k (by omega); omega)) h0), hg⟩
        · exact pfaffian_as_determinant_of_submatrix g' hg'
      · exact V.sub_mem (V.sub_mem he1 h_selector_def) maps_to_approx
      · have e0 : (-((k + 1 : ℕ) : ℤ) - 1) = j - 1 := by rw [hj]; push_cast; ring
        rw [e0]
        exact (lo L (-h) (j - 1)).sub_mem intertwining_structured_decomposition_partition_3 hX
      · rw [hDs]
        exact bound_sub_weight_decomposition_proximity v (bound_sub_weight_decomposition_proximity v (vec_val_monotone_radius v h_ratio_bound_4 bound_iterated) (vec_val_monotone_radius v ring_equiv_mul_div_identity k_leq_R_bound)) (vec_val_monotone_radius v h_witness_72 card_le_two_pow_T)
      · rw [List.prod_cons, Units.val_mul, ← mulVec_mulVec, h_component_weight_3, gl_action_decompose,
          show h + m - e = h + (m - e) by abel, mulVec_add, hgh]
        abel
  obtain ⟨s, e, hs1, pfaffian_as_determinant_of_submatrix, -, e2_intertwining, -, h_component_weight_3⟩ := inv c le_rfl
  rw [lo_below_bounded_trivial L hz (by omega : -(c : ℤ) - 1 < -c), Submodule.mem_bot] at e2_intertwining
  exact ⟨s, hs1, pfaffian_as_determinant_of_submatrix, by rw [h_component_weight_3, e2_intertwining, sub_zero]⟩
end

theorem filtered_lifting_under_hypotheses (hG : axiom_set_for_main_theorem) (hE : unipotent_surjection_statement) : filtered_lifting_statement := by
  intro c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := hG c
  obtain ⟨extend_graph_with_multiplicities, hCE⟩ := hE c
  refine ⟨max (1 + shifted_distance_log_sum_bound + iterate_from_step_bound c shifted_distance_log_sum_bound c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b h_theta_param V h r hz hh hV h_not_in_ideal_2 h0 hr
  have hb := bound_at_least_one_weight_decomposition_proximity L v h_theta_param
  have hz' := bounded_by_neg L hz
  have special_repr_impl : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, Matrix.neg_mulVec]; exact V.neg_mem (hV h h_not_in_ideal_2 x hx)
  have holo_deriv_eq := h_obtained_16 n L K v b h_theta_param (-h) hz' (bound_neg_weight_decomposition_proximity v hh)
  obtain ⟨h_unipotent_radical_subgroup, -, -⟩ := hCE n L K v b h_theta_param
  refine ⟨fun m hm h_m_le_n_2 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩ := main_construction_theorem_weight_decomposition_proximity L v h_theta_param hV hz' special_repr_impl holo_deriv_eq h0 hr hm h_m_le_n_2
    exact ⟨s.prod, ⟨s, hs1.le, rfl, condition_monotone_in_r L v pfaffian_as_determinant_of_submatrix
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, h_unit_valuation⟩
  obtain ⟨s, hs1, rfl, pfaffian_as_determinant_of_submatrix⟩ := hu
  have h_respects_complexes : list_val_condition L v V (-h) r s := pfaffian_as_determinant_of_submatrix
  have hinv : list_val_condition L v V (-h) r (s.map (·⁻¹)).reverse := inverse_list_satisfies_condition L v h_respects_complexes
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨prod_in_group L v h_respects_complexes, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => prod_action_decreases_lo L v hz' h_respects_complexes hy, ?_⟩
  · refine matrix_val_monotone_radius v (prod_minus_one_bounded L v hz' h_theta_param h0 hr h_respects_complexes) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => list_prod_gl_preserves_submodule L v hV hz' h_respects_complexes hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact list_prod_gl_preserves_submodule L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : list_val_condition L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ unipotent_radical_subgroup L K :=
        (unipotent_radical_subgroup L K).mul_mem ((unipotent_radical_subgroup L K).inv_mem (prod_in_group L v h_respects_complexes)) (prod_in_group L v hs'')
      have hm : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (h_unipotent_radical_subgroup hmem).1).1
      refine fixed_element_is_trivial L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := prod_action_decreases_lo L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact prod_action_decreases_lo L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact prod_action_decreases_lo L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (lo_monotone L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)

theorem unconditional_filtered_lifting : filtered_lifting_statement := filtered_lifting_under_hypotheses spectral_projection_statement_weight_decomposition_proximity_3 unipotent_surjection_statement_holds

end almost_complex_lattice_automorphic.weight_decomposition_proximity
