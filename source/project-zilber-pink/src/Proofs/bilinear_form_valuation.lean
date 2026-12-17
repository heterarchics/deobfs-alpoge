import Mathlib
import Proofs.weight_decomposition_proximity_2
import Proofs.projection_adjoint_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix

section h_section_54
variable {K : Type} [Field K] (v : Val K)

theorem nat_valuation_le_one_weight_decomposition_proximity_3 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (v.le_add_dup _ _).trans (max_le ih (by simp))

theorem int_valuation_le_one_weight_decomposition_proximity_3 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using nat_valuation_le_one_weight_decomposition_proximity_3 v k
  · simpa using nat_valuation_le_one_weight_decomposition_proximity_3 v k

theorem trace_valuation_bound_weight_decomposition_proximity_4 {M : ℕ} {r : ℝ} (hr : 0 ≤ r) {A : sq_matrix M K} (h : lifting_condition_integrality_embedding_bounded v r A) : v.ν A.trace ≤ r := by
  show v.ν (∑ i, A i i) ≤ r
  exact sum_bounded_by _ hr fun i _ => h i i

theorem single_basis_valuation {M : ℕ} (k : Fin M) : OpSubgroupStructure v 1 (Pi.single k (1 : K)) := by
  intro i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem scalar_valuation_bound_weight_decomposition_proximity {M : ℕ} {x : vec_2 M K} (hx : x ≠ 0) (β : K) {B : ℝ} (h : ∀ σ, 0 ≤ σ → OpSubgroupStructure v σ x → OpSubgroupStructure v (B * σ) (β • x)) :
    v.ν β ≤ B := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hx (funext hc)
  have kernel_nonzero : (Finset.univ : Finset (Fin M)).Nonempty := ⟨p, Finset.mem_univ _⟩
  set σ := Finset.univ.sup' kernel_nonzero fun k => v.ν (x k)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' kernel_nonzero fun k => v.ν (x k)
  have hσ : OpSubgroupStructure v σ x := fun k => Finset.le_sup' (fun k => v.ν (x k)) (Finset.mem_univ k)
  have hpq_result : 0 < σ := lt_of_lt_of_le (v.ν.pos hp) (hσ p)
  have := h σ hpq_result.le hσ q
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hq] at this
  exact le_of_mul_le_mul_right this hpq_result

end h_section_54

section section_name_49
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] (v : Val K)

theorem ad_valuation_preservation {s : ℝ} (hs : 0 ≤ s) {x : vec_2 n K} (hx : OpSubgroupStructure v s x) : lifting_condition_integrality_embedding_bounded v s (ad L K x) := by
  intro i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact sum_bounded_by _ hs fun k _ => by
    rw [map_mul]
    exact (mul_le_mul (hx k) (int_valuation_le_one_weight_decomposition_proximity_3 v _) (v.ν.nonneg _) hs).trans (by rw [mul_one])

theorem bilinear_form_matrix_identity_weight_decomposition_proximity : transpose_relation L K = (Int.castRingHom K).mapMatrix (Matrix.of fun i j => (L.c i * L.c j).trace) := by
  ext i j; simp [transpose_relation]

theorem bilinear_form_det_valuation_le_one : v.ν (transpose_relation L K).det ≤ 1 := by
  rw [bilinear_form_matrix_identity_weight_decomposition_proximity, ← RingHom.map_det]; exact int_valuation_le_one_weight_decomposition_proximity_3 v _

theorem adjugate_entry_valuation_le_one (i j : Fin n) : v.ν ((transpose_relation L K).adjugate i j) ≤ 1 := by
  rw [bilinear_form_matrix_identity_weight_decomposition_proximity, ← RingHom.map_adjugate]; exact int_valuation_le_one_weight_decomposition_proximity_3 v _

variable {c : ℕ} {b : ℝ}

theorem valuation_constants_bound (h : base_change_data L v c b) : 1 ≤ b ∧ 0 < v.ν (transpose_relation L K).det ∧ (v.ν (transpose_relation L K).det)⁻¹ ≤ b ∧
    ∀ m : ℕ, 0 < m → m ≤ 2 * c → (v.ν (m : K))⁻¹ ≤ b := by
  obtain ⟨-, h2⟩ := h
  rw [map_mul] at h2
  have hF := nat_valuation_le_one_weight_decomposition_proximity_3 v (2 * c).factorial
  have hD := bilinear_form_det_valuation_le_one (L := L) v
  have hF0 := v.ν.nonneg ((2 * c).factorial : K)
  have hD0 := v.ν.nonneg (transpose_relation L K).det
  have hb : 0 ≤ b := by
    by_contra hb; push_neg at hb
    have : b * (v.ν ((2 * c).factorial : K) * v.ν (transpose_relation L K).det) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb.le (mul_nonneg hF0 hD0)
    linarith
  have h_prime_2 : 0 < v.ν (transpose_relation L K).det := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, mul_zero] at h2; linarith
  refine ⟨?_, h_prime_2, ?_, ?_⟩
  · nlinarith [mul_le_one₀ hF hD0 hD]
  · rw [inv_le_iff_one_le_mul₀ h_prime_2]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 hF)) hD0]
  · intro m hm unitary_inverse_product
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm unitary_inverse_product
    have hmp : 0 < v.ν (m : K) := by
      have : v.ν ((2 * c).factorial : K) * v.ν (transpose_relation L K).det > 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have hF' : 0 < v.ν ((2 * c).factorial : K) := pos_of_mul_pos_left this hD0
      rw [hk, Nat.cast_mul, map_mul] at hF'
      exact pos_of_mul_pos_left hF' (v.ν.nonneg _)
    rw [hk, Nat.cast_mul, map_mul] at h2
    have from_membership := nat_valuation_le_one_weight_decomposition_proximity_3 v k
    rw [inv_le_iff_one_le_mul₀ hmp]
    calc (1 : ℝ) ≤ b * (v.ν (m : K) * v.ν (k : K) * v.ν (transpose_relation L K).det) := h2
      _ ≤ b * (v.ν (m : K) * 1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply mul_le_mul (mul_le_mul_of_nonneg_left from_membership (v.ν.nonneg _)) hD hD0 (by positivity)
      _ = b * v.ν (m : K) := by ring

theorem matrix_vector_valuation_lower_bound (h : base_change_data L v c b) {y : vec_2 n K} {s : ℝ} (hs : 0 ≤ s) (hy : OpSubgroupStructure v s (transpose_relation L K *ᵥ y)) : OpSubgroupStructure v (b * s) y := by
  obtain ⟨hb, h_prime_2, h_param_power_bound, -⟩ := valuation_constants_bound v h
  have h1 : (transpose_relation L K).det • y = (transpose_relation L K).adjugate *ᵥ (transpose_relation L K *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, scalar_mul_matVec_commutes, one_mulVec]
  have h2 : OpSubgroupStructure v (1 * s) ((transpose_relation L K).adjugate *ᵥ (transpose_relation L K *ᵥ y)) :=
    lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring (fun i j => adjugate_entry_valuation_le_one v i j) hy zero_le_one hs
  intro l
  have := h2 l
  rw [← h1, one_mul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  have opaque_theorem_in_namespace_Y : v.ν (y l) ≤ s / v.ν (transpose_relation L K).det := by rw [le_div_iff₀ h_prime_2]; linarith
  calc v.ν (y l) ≤ s / v.ν (transpose_relation L K).det := opaque_theorem_in_namespace_Y
    _ = (v.ν (transpose_relation L K).det)⁻¹ * s := by ring
    _ ≤ b * s := mul_le_mul_of_nonneg_right h_param_power_bound hs

end section_name_49

section term_qbkkpo
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) (v : Val K)

theorem coefficient_integrality {c : ℕ} {a : vec_2 n K} (ha : a ∈ T) (hz : bounded_representation_data L c a) (j : Fin R.m) : ∃ k : ℤ, R.α j a = k := by
  by_contra hk
  push_neg at hk
  have homogeneous_form_eval_diophantine_approximation_main_2 : R.z j ∈ Module.End.eigenspace (ad L K a).mulVecLin (R.α j a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ((R.span_covers_top a ha).2 j).1]
  have opaque_X_property_from_group_data : R.z j ∈ ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ := by
    have : R.z j ∈ (⊤ : Submodule K (vec_2 n K)) := Submodule.mem_top
    rw [← hz] at this
    have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L a i) ≤
        ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ :=
      iSup₂_le fun k hk => le_iSup₂_of_le (f := fun μ (_ : μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c)) =>
        Module.End.eigenspace (ad L K a).mulVecLin μ) (k : K) ⟨k, hk, rfl⟩ le_rfl
    exact hle this
  have hnot : R.α j a ∉ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c) := by
    rintro ⟨k, -, hk'⟩; exact hk k hk'.symm
  have hd := (Module.End.eigenspaces_iSupIndep (ad L K a).mulVecLin).disjoint_biSup hnot
  have := Submodule.disjoint_def.1 hd _ homogeneous_form_eval_diophantine_approximation_main_2 opaque_X_property_from_group_data
  exact z_i_nonzero R j this

theorem ad_expansion_formula_weight_decomposition_proximity {s : vec_2 n K} (hs : s ∈ T) : ad L K s = ∑ j, R.α j s • R.π j := by
  refine matVec_eq_of_eq_on_all fun y => ?_
  rw [ad_L_expansion R hs, Matrix.sum_mulVec]
  simp only [scalar_mul_matVec_commutes]

theorem valuation_bound_under_projection {c : ℕ} {b : ℝ} (ok : base_change_data L v c b) (hπ : ∀ i, lifting_condition_integrality_embedding_bounded v b (R.π i)) {a : vec_2 n K} (ha : a ∈ T)
    (hz : bounded_representation_data L c a) : OpSubgroupStructure v (b * b) a := by
  obtain ⟨hb, -⟩ := valuation_constants_bound v ok
  refine matrix_vector_valuation_lower_bound v ok (by linarith) fun k => ?_
  have e1 : (transpose_relation L K *ᵥ a) k = Pi.single k 1 ⬝ᵥ transpose_relation L K *ᵥ a := by rw [single_dotProduct, one_mul]
  rw [e1, almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, ad_expansion_formula_weight_decomposition_proximity R ha, Finset.mul_sum, Matrix.trace_sum]
  refine sum_bounded_by _ (by linarith) fun j _ => ?_
  obtain ⟨m, hm⟩ := coefficient_integrality R ha hz j
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, map_mul, hm]
  have h1 := trace_valuation_bound_weight_decomposition_proximity_4 v (by linarith : (0 : ℝ) ≤ 1 * b)
    (lifting_condition_integrality_embedding_bounded.mul (ad_valuation_preservation (L := L) v zero_le_one (single_basis_valuation v k)) (hπ j) zero_le_one (by linarith))
  calc v.ν (m : K) * v.ν (ad L K (Pi.single k 1) * R.π j).trace ≤ 1 * (1 * b) :=
        mul_le_mul (int_valuation_le_one_weight_decomposition_proximity_3 v m) h1 (v.ν.nonneg _) zero_le_one
    _ = b := by ring

end term_qbkkpo

section section_aux
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {K : Type} [Field K] [CharZero K]

def trace_bilinear_form_weight_decomposition_proximity (L : structure_alt_jac n) (e : sq_matrix n K) (b : vec_2 n K) : vec_2 n K →ₗ[K] K where
  toFun a := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
  map_add' x y := by simp only [mulVec_add, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, add_mul, Matrix.trace_add]
  map_smul' c x := by
    simp only [mulVec_smul, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

theorem trace_bilinear_form_apply (e : sq_matrix n K) (a b : vec_2 n K) :
    trace_bilinear_form_weight_decomposition_proximity L e b a = (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := rfl

theorem trace_bilinear_form_symmetric {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (a b : vec_2 n K) :
    trace_bilinear_form_weight_decomposition_proximity L e b a = trace_bilinear_form_weight_decomposition_proximity L e a b := by
  have hA := directed_by_r _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  rw [trace_bilinear_form_apply, trace_bilinear_form_apply, mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]

theorem trace_bilinear_form_invariant_under_projection {e : sq_matrix n K} (he : e * e = e) (a b : vec_2 n K) : trace_bilinear_form_weight_decomposition_proximity L e (e *ᵥ b) a = trace_bilinear_form_weight_decomposition_proximity L e b a := by
  have h2 : e *ᵥ (e *ᵥ b) = e *ᵥ b := by rw [mulVec_mulVec, he]
  rw [trace_bilinear_form_apply, trace_bilinear_form_apply, h2]

theorem trace_bilinear_form_antisymmetry {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (x y b : vec_2 n K) : trace_bilinear_form_weight_decomposition_proximity L e b (ad L K (e *ᵥ x) *ᵥ y) = -trace_bilinear_form_weight_decomposition_proximity L e (ad L K (e *ᵥ x) *ᵥ b) y := by
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := directed_by_r _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (commuting_matrices_matVec hX z).symm
  rw [trace_bilinear_form_apply, trace_bilinear_form_apply, h2, h2, almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties, almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties]
  set X := ad L K (e *ᵥ x)
  set Y := ad L K (e *ᵥ y)
  set Z := ad L K (e *ᵥ b)
  have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
    rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [key]; ring

theorem trace_bilinear_form_orthogonality {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) {e : sq_matrix n K} (he : e * e = e)
    (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    (∀ s ∈ T, trace_bilinear_form_weight_decomposition_proximity L e s (R.z i) = 0) ∧ ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.star_pair_index i → trace_bilinear_form_weight_decomposition_proximity L e (R.z j) (R.z i) = 0 := by
  have valued_unique_under_divisibility := e_fixes_coroot R he directed_by_r hT hi
  have norm_inv_two_complex_le_one : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.span_covers_top _ (c_i_in_T R i)).2 i).1, alpha_at_c_equals_two]
  have hinv := trace_bilinear_form_antisymmetry (L := L) he directed_by_r
  have hs := trace_bilinear_form_symmetric (L := L) he directed_by_r
  have h0 : ∀ a, trace_bilinear_form_weight_decomposition_proximity L e 0 a = 0 := fun a => by rw [hs, map_zero]
  constructor
  · intro s hs'
    have h := hinv (R.c i) (R.z i) s
    rw [valued_unique_under_divisibility, norm_inv_two_complex_le_one, (R.span_covers_top _ (c_i_in_T R i)).1 s hs', h0, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · intro j hj hj2
    obtain ⟨s, hs', kernel_nonzero⟩ : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.star_pair_index i) fun s hs => by rw [((R.span_covers_top s hs).2 i).2]; linear_combination hc s hs)
    have transcendence_linear_dependence_from_unique_derivation := e_maps_T_to_T R hT hs'
    have h := hinv s (R.z i) (R.z j)
    rw [((R.span_covers_top _ transcendence_linear_dependence_from_unique_derivation).2 i).1, ((R.span_covers_top _ transcendence_linear_dependence_from_unique_derivation).2 j).1, alpha_invariant_under_e R directed_by_r hT hi hs', alpha_invariant_under_e R directed_by_r hT hj hs', map_smul,
      smul_eq_mul, ← hs (R.α j s • R.z j) (R.z i), map_smul, smul_eq_mul, hs (R.z j) (R.z i)] at h
    have h2 : (R.α i s + R.α j s) * trace_bilinear_form_weight_decomposition_proximity L e (R.z j) (R.z i) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left kernel_nonzero

theorem projection_eigenvalue_existence {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) (j : Fin R.m) (M : sq_matrix n K) :
    ∃ β : K, R.π j *ᵥ (M *ᵥ R.z j) = β • R.z j ∧ (R.π j * M).trace = β := by
  obtain ⟨p, hp⟩ : ∃ p, R.z j p ≠ 0 := by
    by_contra hc; push_neg at hc; exact z_i_nonzero R j (funext hc)
  obtain ⟨r, hrd⟩ : ∃ r : vec_2 n K, r = fun q => R.π j p q / R.z j p := ⟨_, rfl⟩
  have hr : ∀ y, R.π j *ᵥ y = (r ⬝ᵥ y) • R.z j := by
    intro y
    obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j y
    have hcp : c = (R.π j *ᵥ y) p / R.z j p := by
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hp, mul_one]
    rw [hc, hcp]
    congr 1
    simp only [hrd, dotProduct, mulVec, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hπ : R.π j = Matrix.vecMulVec (R.z j) r := by
    refine matVec_eq_of_eq_on_all fun y => ?_
    rw [hr]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  refine ⟨r ⬝ᵥ (M *ᵥ R.z j), hr _, ?_⟩
  rw [hπ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem projection_commutes_with_idempotent {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) {e : sq_matrix n K} (he : e * e = e)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) (y : vec_2 n K) :
    R.π i *ᵥ (e *ᵥ y) = e *ᵥ (R.π i *ᵥ y) := by
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  have hpj : ∀ j, R.π i *ᵥ (e *ᵥ (R.π j *ᵥ y)) = if i = j then e *ᵥ (R.π j *ᵥ y) else 0 := by
    intro j
    obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j y
    rw [hc, mulVec_smul, mulVec_smul]
    rcases idempotent_eacts_on_z_as_zero_or_one R he hT j with h | h
    · rw [h, pi_k_acts_on_z_j]; split_ifs <;> simp
    · rw [h, mulVec_zero]; simp
  rw [hd, mulVec_add, pi_k_annihilates_T R i (e_maps_T_to_T R hT (R.dec y).1), zero_add, mulVec_sum]
  simp_rw [hpj]
  simp

end section_aux

section h_apply_property_8
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (vec_2 n K)}
  (R : weight_space_structure L T) (v : Val K)

theorem valuation_bound_monotone_weight_decomposition_proximity_2 {M : ℕ} {s s' : ℝ} {x : vec_2 M K} (h : OpSubgroupStructure v s x) (hs : s ≤ s') : OpSubgroupStructure v s' x := fun i => (h i).trans hs

theorem adjoint_idempotent_inner_product {M : ℕ} {e' A : sq_matrix M K} (h : e'ᵀ * A = A * e') (u x : vec_2 M K) :
    (e' *ᵥ u) ⬝ᵥ A *ᵥ x = u ⬝ᵥ A *ᵥ (e' *ᵥ x) := by
  rw [← vecMul_transpose e' u, ← dotProduct_mulVec, mulVec_mulVec, h, ← mulVec_mulVec]

theorem valuation_bound_via_matrix_entries {c : ℕ} {b : ℝ} (h_out_component : base_change_data L' v c b) {u : vec_2 n' K} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ k, v.ν (u ⬝ᵥ transpose_relation L' K *ᵥ Pi.single k 1) ≤ s) : OpSubgroupStructure v (b * s) u :=
  matrix_vector_valuation_lower_bound v h_out_component hs fun k => by
    have e1 : (transpose_relation L' K *ᵥ u) k = u ⬝ᵥ transpose_relation L' K *ᵥ Pi.single k 1 := by
      rw [almost_complex_lattice_automorphic.L.dot_product_symmetry, single_dotProduct, one_mul]
    rw [e1]; exact h k

theorem valuation_bound_via_idempotent_factorization {c : ℕ} {b : ℝ} (h_out_component : base_change_data L' v c b) (hc : 2 * n ≤ c) {e : sq_matrix n K} {e' : sq_matrix n' K}
    {φ : Matrix (Fin n') (Fin n) K} (hp : analytic_path_structure L L' e e' φ) (group_action_jet_smoothness : R.bounded_by_s_class e) (coroot_commutes_with_other_e : lifting_condition_integrality_embedding_bounded v b e') (hgd : R.hypothesis_structure_nonzero_weights v φ b) :
    R.TransferData v e φ (b ^ 6) := by
  obtain ⟨hb, -, -, hm⟩ := valuation_constants_bound v h_out_component
  have corollary_Q : (0 : ℝ) ≤ b := by linarith
  have h_place_height : (0 : ℝ) ≤ b * b := mul_nonneg corollary_Q corollary_Q
  have hinj := morphism_injectivity_on_eigenspace hp
  obtain ⟨q, q', zero_character_bounded_denominator, hq4, -, -, h_eq_q⟩ := trace_form_scaling_existence R hp group_action_jet_smoothness
  have hp' := hp
  obtain ⟨⟨he, -, directed_by_r, -, -⟩, ⟨h_idempotent_approx_2, h_second_component_14, -, -, -⟩, hpe, hr, hpa⟩ := hp'
  obtain ⟨hT, lower_bound_d, -⟩ := group_action_jet_smoothness
  have hqb : (v.ν (q : K))⁻¹ ≤ b := hm q zero_character_bounded_denominator (by omega)
  have h2b : (v.ν (2 : K))⁻¹ ≤ b := by
    have := hm 2 (by norm_num) (by have := h_out_component.1; omega)
    simpa using this
  have hψ : ∀ w y, φ *ᵥ (ad L K (e *ᵥ w) *ᵥ y) = ad L' K (φ *ᵥ w) *ᵥ (φ *ᵥ y) := fun w y => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hκ : ∀ a w, v.ν ((φ *ᵥ a) ⬝ᵥ transpose_relation L' K *ᵥ (φ *ᵥ w)) ≤ b * v.ν (trace_bilinear_form_weight_decomposition_proximity L e w a) := by
    intro a w
    have h := h_eq_q a w
    have h_res_eq_zero : (q : K) ≠ 0 := by exact_mod_cast zero_character_bounded_denominator.ne'
    have e1 : (φ *ᵥ a) ⬝ᵥ transpose_relation L' K *ᵥ (φ *ᵥ w) = (q' : K) * trace_bilinear_form_weight_decomposition_proximity L e w a / q := by
      rw [eq_div_iff h_res_eq_zero, mul_comm, h, trace_bilinear_form_apply]
    rw [e1, map_div₀, map_mul, div_eq_mul_inv]
    calc v.ν (q' : K) * v.ν (trace_bilinear_form_weight_decomposition_proximity L e w a) * (v.ν (q : K))⁻¹ ≤ 1 * v.ν (trace_bilinear_form_weight_decomposition_proximity L e w a) * b :=
          mul_le_mul (mul_le_mul_of_nonneg_right (nat_valuation_le_one_weight_decomposition_proximity_3 v q') (v.ν.nonneg _)) hqb (inv_nonneg.2 (v.ν.nonneg _))
            (mul_nonneg zero_le_one (v.ν.nonneg _))
      _ = b * v.ν (trace_bilinear_form_weight_decomposition_proximity L e w a) := by ring
  have hku : ∀ u, e' *ᵥ u = u → ∀ k, ∃ w, OpSubgroupStructure v b (φ *ᵥ w) ∧
      u ⬝ᵥ transpose_relation L' K *ᵥ Pi.single k 1 = u ⬝ᵥ transpose_relation L' K *ᵥ (φ *ᵥ w) := by
    intro u hu k
    have hmem : e' *ᵥ Pi.single k 1 ∈ LinearMap.range φ.mulVecLin := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hw' : φ *ᵥ w = e' *ᵥ Pi.single k 1 := hw
    refine ⟨w, ?_, ?_⟩
    · rw [hw']; exact valuation_bound_monotone_weight_decomposition_proximity_2 v (lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring coroot_commutes_with_other_e (single_basis_valuation v k) corollary_Q zero_le_one) (by rw [mul_one])
    · rw [hw', ← adjoint_idempotent_inner_product h_second_component_14, hu]
  have place_log_norm_eq : ∀ a, e' *ᵥ (φ *ᵥ a) = φ *ᵥ a := by
    intro a
    have : φ *ᵥ a ∈ LinearMap.range e'.mulVecLin := by rw [← hr]; exact ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := this
    have hy' : e' *ᵥ y = φ *ᵥ a := hy
    rw [← hy', mulVec_mulVec, h_idempotent_approx_2]
  have kernel_dist_bound : ∀ j y s, 0 ≤ s → OpSubgroupStructure v s (φ *ᵥ y) → OpSubgroupStructure v (b * s) (φ *ᵥ (R.π j *ᵥ y)) := hgd
  refine ⟨?_, ?_⟩
  · intro i hi j k
    by_cases hx0 : v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k) = 0
    · rw [hx0, mul_zero]; exact pow_nonneg corollary_Q 6
    have hxp : 0 < v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k) := lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hx0)
    have valued_unique_under_divisibility := e_fixes_coroot R he directed_by_r hT hi
    have norm_inv_two_complex_le_one : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.span_covers_top _ (c_i_in_T R i)).2 i).1, alpha_at_c_equals_two]
    obtain ⟨q0, h_prox_bound, -, -⟩ := trace_integer_bound_weight_decomposition_proximity (ad L K (R.c i) * ad L K (R.c i) * e) 4
      (eigenvalues_in_zero_one_two_three_four _ (local_construction_from_fixed_basis_vector R he directed_by_r hT lower_bound_d hi))
    have hcc : trace_bilinear_form_weight_decomposition_proximity L e (R.c i) (R.c i) = q0 := by rw [trace_bilinear_form_apply, valued_unique_under_divisibility]; exact h_prox_bound
    have h_lift_preserves_pair : (2 : K) * trace_bilinear_form_weight_decomposition_proximity L e (R.z (R.star_pair_index i)) (R.z i) = q0 := by
      have h := trace_bilinear_form_antisymmetry (L := L) he directed_by_r (R.z i) (R.z (R.star_pair_index i)) (R.c i)
      have e0 : ad L K (R.z i) *ᵥ R.z (R.star_pair_index i) = R.c i := rfl
      have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, norm_inv_two_complex_le_one, neg_smul]
      rw [hi, e0, e1, trace_bilinear_form_symmetric he directed_by_r (R.z (R.star_pair_index i)) ((-2 : K) • R.z i), map_smul, smul_eq_mul] at h
      linear_combination -h + hcc
    have hX : v.ν (trace_bilinear_form_weight_decomposition_proximity L e (R.z (R.star_pair_index i)) (R.z i)) ≤ b := by
      have left_factor_ne_zero : (2 : K) ≠ 0 := two_ne_zero
      have : trace_bilinear_form_weight_decomposition_proximity L e (R.z (R.star_pair_index i)) (R.z i) = (q0 : K) / 2 := by rw [eq_div_iff left_factor_ne_zero, mul_comm, h_lift_preserves_pair]
      rw [this, map_div₀, div_eq_mul_inv]
      calc v.ν (q0 : K) * (v.ν (2 : K))⁻¹ ≤ 1 * b := mul_le_mul (nat_valuation_le_one_weight_decomposition_proximity_3 v q0) h2b (inv_nonneg.2 (v.ν.nonneg _)) zero_le_one
        _ = b := one_mul b
    have hl : ∀ l, v.ν ((φ *ᵥ R.z i) ⬝ᵥ transpose_relation L' K *ᵥ Pi.single l 1) ≤
        b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k)) := by
      intro l
      obtain ⟨w, hw, exists_lift_with_decomposition⟩ := hku _ (place_log_norm_eq _) l
      rw [exists_lift_with_decomposition]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ corollary_Q)
      obtain ⟨μ, hμ⟩ := pi_k_image_is_scalar_z R (R.star_pair_index i) (e *ᵥ w)
      have hsum : trace_bilinear_form_weight_decomposition_proximity L e w (R.z i) = μ * trace_bilinear_form_weight_decomposition_proximity L e (R.z (R.star_pair_index i)) (R.z i) := by
        rw [← trace_bilinear_form_invariant_under_projection he, trace_bilinear_form_symmetric he directed_by_r (R.z i) (e *ᵥ w)]
        have h_directed : e *ᵥ w = (e *ᵥ w - ∑ j, R.π j *ᵥ (e *ᵥ w)) + ∑ j, R.π j *ᵥ (e *ᵥ w) := by abel
        rw [h_directed, map_add, map_sum, trace_bilinear_form_symmetric he directed_by_r _ (R.z i), (trace_bilinear_form_orthogonality R he directed_by_r hT hi).1 _ (R.dec _).1, zero_add,
          Finset.sum_eq_single (R.star_pair_index i)]
        · rw [hμ, map_smul, smul_eq_mul, trace_bilinear_form_symmetric he directed_by_r (R.z (R.star_pair_index i)) (R.z i)]
        · intro j _ hj
          obtain ⟨h_scalar, log_height_bound_4⟩ := pi_k_image_is_scalar_z R j (e *ᵥ w)
          rw [log_height_bound_4, map_smul, smul_eq_mul, trace_bilinear_form_symmetric he directed_by_r (R.z j) (R.z i)]
          rcases idempotent_eacts_on_z_as_zero_or_one R he hT j with hj' | hj'
          · rw [(trace_bilinear_form_orthogonality R he directed_by_r hT hi).2 j hj' hj, mul_zero]
          · rw [trace_bilinear_form_apply, hj', almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, map_mul]
      have mu_factor : v.ν μ * v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k) ≤ b * b := by
        have hy2 : OpSubgroupStructure v b (φ *ᵥ (e *ᵥ w)) := by rw [mulVec_mulVec, hpe]; exact hw
        have := kernel_dist_bound (R.star_pair_index i) (e *ᵥ w) b corollary_Q hy2 k
        rwa [hμ, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
      have hμ' : v.ν μ ≤ b * b / v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k) := by rw [le_div_iff₀ hxp]; exact mu_factor
      calc v.ν μ * v.ν (trace_bilinear_form_weight_decomposition_proximity L e (R.z (R.star_pair_index i)) (R.z i)) ≤ (b * b / v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k)) * b :=
            mul_le_mul hμ' hX (v.ν.nonneg _) (div_nonneg h_place_height hxp.le)
        _ = b * (b * b) / v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k) := by ring
    have hu := valuation_bound_via_matrix_entries v h_out_component (mul_nonneg corollary_Q (div_nonneg (mul_nonneg corollary_Q h_place_height) hxp.le)) hl j
    calc v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k)
        ≤ b * (b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k))) * v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k) :=
          mul_le_mul_of_nonneg_right hu hxp.le
      _ = b * (b * (b * (b * b))) * ((v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k))⁻¹ * v.ν ((φ *ᵥ R.z (R.star_pair_index i)) k)) := by ring
      _ = b ^ 5 := by rw [inv_mul_cancel₀ hxp.ne']; ring
      _ ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
  · intro s hs r hr0 h_case_eq_2
    have transcendence_linear_dependence_from_unique_derivation := e_maps_T_to_T R hT hs
    have idempotent_mul : e *ᵥ (e *ᵥ s) = e *ᵥ s := by rw [mulVec_mulVec, he]
    have computable_bound_existence_established : 0 ≤ r * (b * b) := mul_nonneg hr0 h_place_height
    have hk : ∀ k, v.ν ((φ *ᵥ (e *ᵥ s)) ⬝ᵥ transpose_relation L' K *ᵥ Pi.single k 1) ≤ b * (r * (b * b)) := by
      intro k
      obtain ⟨w, hw, exists_lift_with_decomposition⟩ := hku _ (place_log_norm_eq _) k
      rw [exists_lift_with_decomposition]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ corollary_Q)
      rw [trace_bilinear_form_apply, idempotent_mul, ad_expansion_formula_weight_decomposition_proximity R transcendence_linear_dependence_from_unique_derivation, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
      refine sum_bounded_by _ computable_bound_existence_established fun j _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, map_mul, Matrix.mul_assoc (R.π j)]
      obtain ⟨β, one_le_exp_beta, h_norm_sq⟩ := projection_eigenvalue_existence R j (ad L K (e *ᵥ w) * e)
      rw [h_norm_sq]
      rcases idempotent_eacts_on_z_as_zero_or_one R he hT j with hj | hj
      · rw [alpha_invariant_under_e R directed_by_r hT hj hs]
        refine mul_le_mul (h_case_eq_2 j hj) ?_ (v.ν.nonneg _) hr0
        refine scalar_valuation_bound_weight_decomposition_proximity v (fun h0 => z_i_nonzero R j (hinj _ hj h0)) β fun σ hσ hx => ?_
        rw [← mulVec_mulVec, hj] at one_le_exp_beta
        have e2 : β • (φ *ᵥ R.z j) = φ *ᵥ (R.π j *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [one_le_exp_beta, mulVec_smul]
        rw [e2]
        have h3 : OpSubgroupStructure v (b * σ) (φ *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hψ]; exact lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring (ad_valuation_preservation v corollary_Q hw) hx corollary_Q hσ
        exact valuation_bound_monotone_weight_decomposition_proximity_2 v (kernel_dist_bound j _ _ (mul_nonneg corollary_Q hσ) h3) (le_of_eq (by ring))
      · have beta_ne_zero : β = 0 := by
          rw [← mulVec_mulVec, hj, mulVec_zero, mulVec_zero] at one_le_exp_beta
          exact (smul_eq_zero.1 one_le_exp_beta.symm).resolve_right (z_i_nonzero R j)
        rw [beta_ne_zero, map_zero, mul_zero]; exact computable_bound_existence_established
    intro k'
    refine ((valuation_bound_via_matrix_entries v h_out_component (mul_nonneg corollary_Q computable_bound_existence_established) hk) k').trans ?_
    calc b * (b * (r * (b * b))) = b ^ 4 * r := by ring
      _ ≤ b ^ 6 * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by norm_num)) hr0

end h_apply_property_8

theorem existence_of_decomposition_holds : growth_bound_def := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, h_out_component⟩, ⟨hps, group_action_jet_smoothness, -⟩, ⟨hbe, h_b_e_scaling, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := group_action_jet_smoothness
  obtain ⟨hT, -, -⟩ := hsl'
  have h_has_fpower_series := hps
  obtain ⟨P_holds_for_algebra_map, -, -, -, -⟩ := h_has_fpower_series
  have h_smooth_frac := P_holds_for_algebra_map
  obtain ⟨he, -, directed_by_r, -, -⟩ := h_smooth_frac
  obtain ⟨hb, -⟩ := valuation_constants_bound v ok
  have corollary_Q : (0 : ℝ) ≤ b := by linarith
  refine ⟨valuation_bound_via_idempotent_factorization R v h_out_component (by omega) hps group_action_jet_smoothness h_b_e_scaling hgd,
    valuation_bound_via_idempotent_factorization R v ok (by omega) ⟨P_holds_for_algebra_map, P_holds_for_algebra_map, he, rfl, fun a => ?_⟩ group_action_jet_smoothness hbe ?_, ?_⟩
  · exact (directed_by_r _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show OpSubgroupStructure v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← projection_commutes_with_idempotent R he hT j y]
    exact lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring (hπ j) hy corollary_Q hs
  · intro a ha hz
    exact valuation_bound_monotone_weight_decomposition_proximity_2 v (valuation_bound_under_projection R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])

end almost_complex_lattice_automorphic.weight_decomposition_proximity
