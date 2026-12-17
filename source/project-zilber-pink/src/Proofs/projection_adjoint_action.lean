import Mathlib
import Proofs.weight_decomposition_proximity_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix

section section_name_109
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T)

theorem pi_k_annihilates_T (k : Fin R.m) {s : vec_2 n K} (hs : s ∈ T) : R.π k *ᵥ s = 0 := (R.existence_of_commuting_projection k).2.2.2 s hs

theorem pi_k_acts_on_z_j (k j : Fin R.m) : R.π k *ᵥ R.z j = if k = j then R.z j else 0 := by
  split_ifs with h
  · subst h; exact (R.existence_of_commuting_projection k).2.1
  · exact (R.existence_of_commuting_projection j).2.2.1 k h

theorem pi_k_image_is_scalar_z (k : Fin R.m) (y : vec_2 n K) : ∃ c : K, R.π k *ᵥ y = c • R.z k := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
  exact ⟨c, hc.symm⟩

theorem pi_k_pi_j_composition (k j : Fin R.m) (y : vec_2 n K) :
    R.π k *ᵥ (R.π j *ᵥ y) = if k = j then R.π j *ᵥ y else 0 := by
  obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j y
  rw [hc, mulVec_smul, pi_k_acts_on_z_j]
  split_ifs <;> simp

theorem mem_T_iff_all_pi_zero (y : vec_2 n K) : y ∈ T ↔ ∀ k, R.π k *ᵥ y = 0 := by
  constructor
  · intro hy k; exact pi_k_annihilates_T R k hy
  · intro h
    have := (R.dec y).1
    simpa [h] using this

theorem ad_L_expansion {s : vec_2 n K} (hs : s ∈ T) (y : vec_2 n K) :
    ad L K s *ᵥ y = ∑ j, R.α j s • (R.π j *ᵥ y) := by
  have ht := (R.dec y).1
  have e1 : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  conv_lhs => rw [e1]
  rw [mulVec_add, (R.span_covers_top s hs).1 _ ht, zero_add, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j y
  rw [hc, mulVec_smul, ((R.span_covers_top s hs).2 j).1, smul_comm]

theorem pi_k_ad_L_eigenvalue {s : vec_2 n K} (hs : s ∈ T) (k : Fin R.m) (y : vec_2 n K) :
    R.π k *ᵥ (ad L K s *ᵥ y) = R.α k s • (R.π k *ᵥ y) := by
  rw [ad_L_expansion R hs, mulVec_sum]
  simp_rw [mulVec_smul, pi_k_pi_j_composition]
  simp

theorem c_i_in_T (i : Fin R.m) : R.c i ∈ T := (R.co i).1
theorem alpha_c_equals_A_weight_decomposition_proximity (i j : Fin R.m) : R.α j (R.c i) = (R.A i j : K) := ((R.co i).2.2 j).1
theorem z_i_nonzero (i : Fin R.m) : R.z i ≠ 0 := (R.existence_of_commuting_projection i).1

theorem alpha_at_c_equals_two [CharZero K] (i : Fin R.m) : R.α i (R.c i) = 2 := by
  rw [alpha_c_equals_A_weight_decomposition_proximity, (R.co i).2.1]; norm_num

theorem alpha_nonzero_on_T [CharZero K] (i : Fin R.m) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨R.c i, c_i_in_T R i, by rw [alpha_at_c_equals_two]; norm_num⟩

theorem alpha_separates_indices (i j : Fin R.m) (h : i ≠ j) : ∃ s ∈ T, R.α i s ≠ R.α j s := by
  by_contra hc
  push_neg at hc
  exact h (R.inj i j hc)

theorem eigenvector_is_scalar_z [CharZero K] (i : Fin R.m) {y : vec_2 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = R.α i s • y) :
    ∃ c : K, y = c • R.z i := by
  have hk : ∀ k, k ≠ i → R.π k *ᵥ y = 0 := by
    intro k hk
    obtain ⟨s, hs, kernel_nonzero⟩ := alpha_separates_indices R k i hk
    have h1 := pi_k_ad_L_eigenvalue R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (R.α i s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm kernel_nonzero
    · exact h
  obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R i y
  refine ⟨c, ?_⟩
  obtain ⟨s, hs, kernel_nonzero⟩ := alpha_nonzero_on_T R i
  have e1 := hy s hs
  have e2 : ad L K s *ᵥ y = R.α i s • (R.π i *ᵥ y) := by
    rw [ad_L_expansion R hs, Finset.sum_eq_single i (fun k _ hki => by rw [hk k hki, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
  have : R.α i s • (y - R.π i *ᵥ y) = 0 := by rw [smul_sub, ← e1, ← e2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact absurd h kernel_nonzero
  · rw [← hc]; exact sub_eq_zero.1 h

theorem involution_is_involutive_weight_decomposition_proximity (i : Fin R.m) : R.star_pair_index (R.star_pair_index i) = i :=
  R.inj _ _ fun s hs => by rw [((R.span_covers_top s hs).2 (R.star_pair_index i)).2, ((R.span_covers_top s hs).2 i).2, neg_neg]

theorem involution_has_no_fixed_point [CharZero K] (i : Fin R.m) : R.star_pair_index i ≠ i := by
  intro h
  obtain ⟨s, hs, kernel_nonzero⟩ := alpha_nonzero_on_T R i
  have := ((R.span_covers_top s hs).2 i).2
  rw [h] at this
  exact kernel_nonzero (by linear_combination this / 2)

end section_name_109

section section_block_2
variable {K : Type} [Field K] {N : ℕ}

theorem scalar_mul_matVec_commutes {M : ℕ} (c : K) (A : sq_matrix M K) (x : vec_2 M K) : (c • A) *ᵥ x = c • (A *ᵥ x) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matVec_eq_of_eq_on_all {M : ℕ} {A B : sq_matrix M K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem mat_eq_of_matVec_eq {M M' : ℕ} {A B : Matrix (Fin M') (Fin M) K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem commuting_matrices_matVec {M : ℕ} {A e : sq_matrix M K} (h : A * e = e * A) (y : vec_2 M K) : A *ᵥ (e *ᵥ y) = e *ᵥ (A *ᵥ y) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]

theorem sl2_lowering_vanishes [CharZero K] {H E F : sq_matrix N K} (hef : E * F - F * E = H) (h_le_4 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : vec_2 N K} (boolean_component_weight : H *ᵥ v = 0) (h1 : E *ᵥ (E *ᵥ v) = 0)
    (h2 : F *ᵥ (F *ᵥ v) = 0) (h3 : F *ᵥ (F *ᵥ (E *ᵥ v)) = 0) : E *ᵥ v = 0 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_4
    simp only [sub_mulVec, ← mulVec_mulVec, scalar_mul_matVec_commutes] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, scalar_mul_matVec_commutes] at this
    exact sub_eq_iff_eq_add'.1 this
  have hu : H *ᵥ (F *ᵥ v) = (-2 : K) • (F *ᵥ v) := by rw [C, boolean_component_weight, mulVec_zero, zero_add]
  have h_nested_poly_bounded : F *ᵥ (E *ᵥ v) = E *ᵥ (F *ᵥ v) := by rw [A v, boolean_component_weight, add_zero]
  have A' := A (F *ᵥ v)
  rw [h2, mulVec_zero, hu] at A'
  have h_matrix_identity : F *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ v) := by
    rw [h_nested_poly_bounded, eq_sub_of_add_eq A'.symm]; simp
  have hu0 : F *ᵥ v = 0 := by
    rw [h3] at h_matrix_identity
    exact (smul_eq_zero.1 h_matrix_identity.symm).resolve_left two_ne_zero
  have h_fe_mul_vec_zero : F *ᵥ (E *ᵥ v) = 0 := by rw [h_nested_poly_bounded, hu0, mulVec_zero]
  have split_factor : H *ᵥ (E *ᵥ v) = (2 : K) • (E *ᵥ v) := by rw [B, boolean_component_weight, mulVec_zero, zero_add]
  have A2 := A (E *ᵥ v)
  rw [h_fe_mul_vec_zero, mulVec_zero, h1, mulVec_zero, zero_add, split_factor] at A2
  exact (smul_eq_zero.1 A2.symm).resolve_left two_ne_zero

end section_block_2


section section_name_8
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T)

include R in
theorem e_maps_T_to_T {e : sq_matrix n K} (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {s : vec_2 n K} (hs : s ∈ T) :
    e *ᵥ s ∈ T := by
  rw [mem_T_iff_all_pi_zero R]
  intro k
  have h0 : ad L K (R.c k) *ᵥ (e *ᵥ s) = 0 := by
    rw [commuting_matrices_matVec (hT _ (c_i_in_T R k)), (R.span_covers_top _ (c_i_in_T R k)).1 s hs, mulVec_zero]
  have := pi_k_ad_L_eigenvalue R (c_i_in_T R k) k (e *ᵥ s)
  rw [h0, mulVec_zero, alpha_at_c_equals_two] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

theorem idempotent_eacts_on_z_as_zero_or_one {e : sq_matrix n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) :
    e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0 := by
  obtain ⟨c, hc⟩ := eigenvector_is_scalar_z R i (y := e *ᵥ R.z i) fun s hs => by
    rw [commuting_matrices_matVec (hT s hs), ((R.span_covers_top s hs).2 i).1, mulVec_smul]
  have h2 : e *ᵥ (e *ᵥ R.z i) = e *ᵥ R.z i := by rw [mulVec_mulVec, he]
  rw [hc, mulVec_smul, hc, smul_smul] at h2
  have : (c * c - c) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · have : c * (c - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h1
    · right; rw [hc, h0, zero_smul]
    · left; rw [hc, sub_eq_zero.1 h1, one_smul]
  · exact absurd h (z_i_nonzero R i)

theorem alpha_invariant_under_e {e : sq_matrix n K} (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) {s : vec_2 n K} (hs : s ∈ T) :
    R.α i (e *ᵥ s) = R.α i s := by
  have transcendence_linear_dependence_from_unique_derivation := e_maps_T_to_T R hT hs
  have h1 : ad L K (e *ᵥ s) *ᵥ R.z i = R.α i s • R.z i := by
    rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie (L := L) (e *ᵥ s) (R.z i), commuting_matrices_matVec (directed_by_r _ hi) s, almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie (L := L) (R.z i) s,
      ((R.span_covers_top s hs).2 i).1, mulVec_neg, neg_neg, mulVec_smul, hi]
  have h2 := ((R.span_covers_top _ transcendence_linear_dependence_from_unique_derivation).2 i).1
  rw [h1] at h2
  have : (R.α i s - R.α i (e *ᵥ s)) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (z_i_nonzero R i)

theorem e_fixes_dual_z {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.z (R.star_pair_index i) = R.z (R.star_pair_index i) := by
  rcases idempotent_eacts_on_z_as_zero_or_one R he hT (R.star_pair_index i) with h | h
  · exact h
  · exfalso
    have h0 : e *ᵥ R.c i = 0 := by
      show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.star_pair_index i)) = 0
      rw [← commuting_matrices_matVec (directed_by_r _ hi), h, mulVec_zero]
    have := alpha_invariant_under_e R directed_by_r hT hi (c_i_in_T R i)
    rw [h0, map_zero, alpha_at_c_equals_two] at this
    exact two_ne_zero this.symm

theorem e_fixes_coroot {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.c i = R.c i := by
  show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.star_pair_index i)) = ad L K (R.z i) *ᵥ R.z (R.star_pair_index i)
  rw [← commuting_matrices_matVec (directed_by_r _ hi), e_fixes_dual_z R he directed_by_r hT hi]

theorem eigenvector_decomposition_via_projections {β : vec_2 n K → K} {y : vec_2 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = β s • y) {s₀ : vec_2 n K}
    (hs₀ : s₀ ∈ T) (hb : β s₀ ≠ 0) :
    y = ∑ k, R.π k *ᵥ y ∧ ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
  have hk : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
    intro k hk s hs
    have h1 := pi_k_ad_L_eigenvalue R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (β s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hk
  refine ⟨?_, hk⟩
  have e1 := hy s₀ hs₀
  rw [ad_L_expansion R hs₀] at e1
  have e2 : ∑ j, R.α j s₀ • (R.π j *ᵥ y) = β s₀ • ∑ j, R.π j *ᵥ y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R.π j *ᵥ y = 0
    · rw [h, smul_zero, smul_zero]
    · rw [hk j h s₀ hs₀]
  rw [e2] at e1
  have : β s₀ • (y - ∑ j, R.π j *ᵥ y) = 0 := by rw [smul_sub, e1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hb)

theorem sl2_triple_commutation_relations (i : Fin R.m) :
    ad L K (R.z i) * ad L K (R.z (R.star_pair_index i)) - ad L K (R.z (R.star_pair_index i)) * ad L K (R.z i) = ad L K (R.c i) ∧
    ad L K (R.c i) * ad L K (R.z i) - ad L K (R.z i) * ad L K (R.c i) = (2 : K) • ad L K (R.z i) ∧
    ad L K (R.c i) * ad L K (R.z (R.star_pair_index i)) - ad L K (R.z (R.star_pair_index i)) * ad L K (R.c i) = (-2 : K) • ad L K (R.z (R.star_pair_index i)) := by
  refine ⟨(almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties _ _).symm, ?_, ?_⟩
  · rw [← almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties, ((R.span_covers_top _ (c_i_in_T R i)).2 i).1, alpha_at_c_equals_two, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds]
  · rw [← almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties, ((R.span_covers_top _ (c_i_in_T R i)).2 (R.star_pair_index i)).1, ((R.span_covers_top _ (c_i_in_T R i)).2 i).2, alpha_at_c_equals_two, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds]
    all_goals norm_num

theorem idempotent_annihilates_zi_adjoint {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (group_action_jet_smoothness : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.star_pair_index i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    (i : Fin R.m) (h : ∀ s ∈ T, R.α i (e *ᵥ s) = 0) : ad L K (R.z i) * e = 0 := by
  have hi : e *ᵥ R.z i = 0 := by
    rcases idempotent_eacts_on_z_as_zero_or_one R he hT i with h1 | h1
    · have := alpha_invariant_under_e R directed_by_r hT h1 (c_i_in_T R i)
      rw [h (R.c i) (c_i_in_T R i), alpha_at_c_equals_two] at this
      exact absurd this.symm two_ne_zero
    · exact h1
  have hz : ∀ j, e *ᵥ R.z j = R.z j → ad L K (R.z i) *ᵥ R.z j = 0 := by
    intro j hj
    have hng := e_fixes_dual_z R he directed_by_r hT hj
    have hij : i ≠ j := fun h' => z_i_nonzero R i (by rw [← h'] at hj; rw [← hj, hi])
    have hinj : i ≠ R.star_pair_index j := fun h' => z_i_nonzero R i (by rw [← h'] at hng; rw [← hng, hi])
    have hcj : R.α i (R.c j) = 0 := by rw [← e_fixes_coroot R he directed_by_r hT hj]; exact h _ (c_i_in_T R j)
    obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := sl2_triple_commutation_relations R j
    have boolean_component_weight : ad L K (R.c j) *ᵥ R.z i = 0 := by rw [((R.span_covers_top _ (c_i_in_T R j)).2 i).1, hcj, zero_smul]
    have h1 : ad L K (R.z j) *ᵥ (ad L K (R.z j) *ᵥ R.z i) = 0 := group_action_jet_smoothness j i hj hij hinj
    have h2 : ad L K (R.z (R.star_pair_index j)) *ᵥ (ad L K (R.z (R.star_pair_index j)) *ᵥ R.z i) = 0 :=
      group_action_jet_smoothness (R.star_pair_index j) i hng hinj (by rw [involution_is_involutive_weight_decomposition_proximity]; exact hij)
    set w := ad L K (R.z j) *ᵥ R.z i with hw
    have hwt : ∀ s ∈ T, ad L K s *ᵥ w = (R.α i s + R.α j s) • w := by
      intro s hs
      rw [hw, almost_complex_lattice_automorphic.L.twisted_discriminant, ((R.span_covers_top s hs).2 j).1, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, scalar_mul_matVec_commutes, ((R.span_covers_top s hs).2 i).1, mulVec_smul,
        add_smul]
      abel
    have h3 : ad L K (R.z (R.star_pair_index j)) *ᵥ (ad L K (R.z (R.star_pair_index j)) *ᵥ w) = 0 := by
      have hb : R.α i (R.c j) + R.α j (R.c j) ≠ 0 := by rw [hcj, alpha_at_c_equals_two]; norm_num
      obtain ⟨d1, d2⟩ := eigenvector_decomposition_via_projections R hwt (c_i_in_T R j) hb
      rw [d1, mulVec_sum, mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : R.π k *ᵥ w = 0
      · rw [hk, mulVec_zero, mulVec_zero]
      · have hak := d2 k hk
        obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R k w
        have hkj : k ≠ R.star_pair_index j := by
          intro h'
          have := hak _ (c_i_in_T R j)
          rw [h', ((R.span_covers_top _ (c_i_in_T R j)).2 j).2, hcj, alpha_at_c_equals_two] at this
          norm_num at this
        have hkj' : k ≠ R.star_pair_index (R.star_pair_index j) := by
          rw [involution_is_involutive_weight_decomposition_proximity]
          intro h'
          obtain ⟨s, hs, kernel_nonzero⟩ := alpha_nonzero_on_T R i
          have := hak s hs
          rw [h'] at this
          exact kernel_nonzero (by linear_combination -this)
        rw [hc, mulVec_smul, mulVec_smul, group_action_jet_smoothness (R.star_pair_index j) k hng hkj hkj', smul_zero]
    rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie (L := L) (R.z i) (R.z j), sl2_lowering_vanishes t1 t2 sum_bounded_by_next_growth boolean_component_weight h1 h2 h3, neg_zero]
  refine matVec_eq_of_eq_on_all fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  rw [hd, mulVec_add, mulVec_sum]
  have ht : ad L K (R.z i) *ᵥ (e *ᵥ (y - ∑ j, R.π j *ᵥ y)) = 0 := by
    have hT' := e_maps_T_to_T R hT (R.dec y).1
    rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, ((R.span_covers_top _ hT').2 i).1, h _ (R.dec y).1, zero_smul, neg_zero]
  rw [ht, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j y
  rw [hc, mulVec_smul, mulVec_smul]
  rcases idempotent_eacts_on_z_as_zero_or_one R he hT j with hj | hj
  · rw [hj, hz j hj, smul_zero]
  · rw [hj, mulVec_zero, smul_zero]

end section_name_8

section h_section_56
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem no_infinite_weight_chain {H : sq_matrix N K} (a : K) (w : ℕ → vec_2 N K) (hw : ∀ j, w j ≠ 0) (hH : ∀ j : ℕ, H *ᵥ w j = (a + 2 * j) • w j) :
    False := by
  have hli : LinearIndependent K w := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' H) (fun j : ℕ => a + 2 * j) ?_ w fun j => ?_
    · intro i j hij
      have : (2 : K) * i = 2 * j := by simpa using hij
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hH]), hw j⟩
  have := hli.finite
  exact not_finite ℕ

theorem sl2_no_nilpotent_F_eigenvector {H E F : sq_matrix N K} (hef : E * F - F * E = H) (h_le_4 : H * E - E * H = (2 : K) • E)
    {u : vec_2 N K} (hu : u ≠ 0) (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0)
    (hl : ∀ j : ℕ, ((j : K) + 1) * (lam + j) ≠ 0) : False := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_4
    simp only [sub_mulVec, ← mulVec_mulVec, scalar_mul_matVec_commutes] at this
    exact sub_eq_iff_eq_add'.1 this
  let w : ℕ → vec_2 N K := fun j => (E ^ j) *ᵥ u
  have w_not_in_s : ∀ j, w (j + 1) = E *ᵥ w j := fun j => by
    simp only [w]; rw [pow_succ', ← mulVec_mulVec]
  have split_factor : ∀ j : ℕ, H *ᵥ w j = (lam + 2 * j) • w j := by
    intro j
    induction j with
    | zero => simpa [w] using hH
    | succ j ih =>
      rw [w_not_in_s, B, ih, mulVec_smul, ← add_smul]
      congr 1; push_cast; ring
  have h_nested_poly_bounded : ∀ j : ℕ, F *ᵥ w (j + 1) = (-(((j : K) + 1) * (lam + j))) • w j := by
    intro j
    induction j with
    | zero =>
      rw [w_not_in_s]
      have := A (w 0)
      simp only [w, pow_zero, one_mulVec] at this ⊢
      rw [hF, mulVec_zero] at this
      rw [hH] at this
      have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
      rw [h2]; simp
    | succ j ih =>
      rw [w_not_in_s (j + 1)]
      have := A (w (j + 1))
      rw [ih, mulVec_smul, ← w_not_in_s j, split_factor] at this
      have h2 : F *ᵥ (E *ᵥ w (j + 1)) = (-(((j : K) + 1) * (lam + j))) • w (j + 1) - (lam + 2 * ((j + 1 : ℕ) : K)) • w (j + 1) := by
        rw [this]; abel
      rw [h2, ← sub_smul]
      congr 1
      push_cast; ring
  have hnz : ∀ j, w j ≠ 0 := by
    intro j
    induction j with
    | zero => simpa [w] using hu
    | succ j ih =>
      intro h0
      have := h_nested_poly_bounded j
      rw [h0, mulVec_zero] at this
      exact ih ((smul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (hl j)))
  exact no_infinite_weight_chain lam w hnz split_factor

theorem sl2_weight_upper_bound {H E F : sq_matrix N K} (hef : E * F - F * E = H) (h_le_4 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : vec_2 N K} (cons_le_sum_pairs : v ≠ 0) (m : ℤ) (boolean_component_weight : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : m ≤ 1 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_4
    simp only [sub_mulVec, ← mulVec_mulVec, scalar_mul_matVec_commutes] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, scalar_mul_matVec_commutes] at this
    exact sub_eq_iff_eq_add'.1 this
  by_contra hm
  push_neg at hm
  have is_homogeneous_2 : ∀ (k : ℤ), 1 ≤ k → ∀ j : ℕ, ((j : K) + 1) * ((k : K) + j) ≠ 0 := by
    intro k hk j
    have e1 : ((j : K) + 1) * ((k : K) + j) = (((j + 1 : ℤ) * (k + j) : ℤ) : K) := by push_cast; ring
    rw [e1, Int.cast_ne_zero]
    have : (0 : ℤ) < (j + 1) * (k + j) := by apply mul_pos <;> omega
    exact this.ne'
  have h_h_le_u : H *ᵥ (F *ᵥ v) = ((m - 2 : ℤ) : K) • (F *ᵥ v) := by
    rw [C, boolean_component_weight, mulVec_smul, ← add_smul]; congr 1; push_cast; ring
  by_cases hu : F *ᵥ v = 0
  · exact sl2_no_nilpotent_F_eigenvector hef h_le_4 cons_le_sum_pairs (m : K) boolean_component_weight hu (is_homogeneous_2 m (by omega))
  by_cases m_ge_three : 3 ≤ m
  · exact sl2_no_nilpotent_F_eigenvector hef h_le_4 hu _ h_h_le_u h2 (is_homogeneous_2 (m - 2) (by omega))
  have exponential_inverse_for_level_two : m = 2 := by omega
  subst exponential_inverse_for_level_two
  have h_jet_property : H *ᵥ (F *ᵥ v) = 0 := by rw [h_h_le_u]; all_goals norm_num
  have disjoint_surjective_component : F *ᵥ (E *ᵥ (F *ᵥ v)) = 0 := by
    have := A (F *ᵥ v)
    rw [h2, mulVec_zero, h_jet_property, add_zero] at this
    exact this.symm
  have h_eigenvalue_action : H *ᵥ (E *ᵥ (F *ᵥ v)) = ((2 : ℤ) : K) • (E *ᵥ (F *ᵥ v)) := by
    rw [B, h_jet_property, mulVec_zero, zero_add]; all_goals norm_num
  have trunc_error_bound_2 : E *ᵥ (F *ᵥ v) = 0 := by
    by_contra kernel_nonzero
    exact sl2_no_nilpotent_F_eigenvector hef h_le_4 kernel_nonzero _ h_eigenvalue_action disjoint_surjective_component (is_homogeneous_2 2 (by norm_num))
  have h_nested_poly_bounded : F *ᵥ (E *ᵥ v) = (-2 : K) • v := by
    have := A v
    rw [trunc_error_bound_2, boolean_component_weight] at this
    have h' : F *ᵥ (E *ᵥ v) = -(((2 : ℤ) : K) • v) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h']; all_goals norm_num
  have split_factor : H *ᵥ (E *ᵥ v) = (4 : K) • (E *ᵥ v) := by
    rw [B, boolean_component_weight, mulVec_smul, ← add_smul]; all_goals norm_num
  have mul_vec_identity : E *ᵥ (F *ᵥ (E *ᵥ v)) = (4 : K) • (E *ᵥ v) := by rw [A, h1, mulVec_zero, zero_add, split_factor]
  have h_h_mul_v : H *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [C, split_factor, mulVec_smul, ← add_smul]; all_goals norm_num
  have v_map_identity : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = (6 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [A, mul_vec_identity, mulVec_smul, h_h_mul_v, ← add_smul]; all_goals norm_num
  have h0 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = 0 := by
    rw [h_nested_poly_bounded, mulVec_smul, mulVec_smul, trunc_error_bound_2, smul_zero]
  rw [h0, h_nested_poly_bounded, smul_smul] at v_map_identity
  have := (smul_eq_zero.1 v_map_identity.symm).resolve_right cons_le_sum_pairs
  norm_num at this

theorem sl2_weight_absolute_bound {H E F : sq_matrix N K} (hef : E * F - F * E = H) (h_le_4 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : vec_2 N K} (cons_le_sum_pairs : v ≠ 0) (m : ℤ) (boolean_component_weight : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : |m| ≤ 1 := by
  have a1 := sl2_weight_upper_bound hef h_le_4 hhf cons_le_sum_pairs m boolean_component_weight h1 h2
  have a2 := sl2_weight_upper_bound (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h_le_4, neg_smul])
    cons_le_sum_pairs (-m) (by rw [neg_mulVec, boolean_component_weight]; push_cast; rw [neg_smul]) h2 h1
  rw [abs_le]; constructor <;> omega

end h_section_56

section section_name_84
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T)

theorem matrix_coefficient_bound_weight_decomposition_proximity {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (group_action_jet_smoothness : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.star_pair_index i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) (h1 : j ≠ i) (h2 : j ≠ R.star_pair_index i) : |R.A i j| ≤ 1 := by
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := sl2_triple_commutation_relations R i
  have hng := e_fixes_dual_z R he directed_by_r hT hi
  refine sl2_weight_absolute_bound t1 t2 sum_bounded_by_next_growth (z_i_nonzero R j) (R.A i j) ?_ (group_action_jet_smoothness i j hi h1 h2) (group_action_jet_smoothness (R.star_pair_index i) j hng ?_ ?_)
  · rw [((R.span_covers_top _ (c_i_in_T R i)).2 j).1, alpha_c_equals_A_weight_decomposition_proximity]
  · exact h2
  · rw [involution_is_involutive_weight_decomposition_proximity]; exact h1

theorem matrix_coefficient_at_w_equals_neg_two (i : Fin R.m) : R.A i (R.star_pair_index i) = -2 := by
  have h := alpha_c_equals_A_weight_decomposition_proximity R i (R.star_pair_index i)
  rw [((R.span_covers_top _ (c_i_in_T R i)).2 i).2, alpha_at_c_equals_two] at h
  exact_mod_cast h.symm

theorem matrix_diagonal_entry_equals_two (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1

theorem c_i_is_weight_two_element {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (group_action_jet_smoothness : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.star_pair_index i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) : bounded_representation_data L 2 (R.c i) := by
  have hA : ∀ j, R.A i j ∈ Set.Icc (-(2 : ℕ) : ℤ) (2 : ℕ) := by
    intro j
    by_cases h1 : j = i
    · subst h1; rw [matrix_diagonal_entry_equals_two]; norm_num
    by_cases h2 : j = R.star_pair_index i
    · subst h2; rw [matrix_coefficient_at_w_equals_neg_two]; norm_num
    have := matrix_coefficient_bound_weight_decomposition_proximity R he directed_by_r hT group_action_jet_smoothness hi j h1 h2
    rw [abs_le] at this
    constructor <;> push_cast <;> omega
  rw [bounded_representation_data, eq_top_iff]
  intro y _
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
  · refine Submodule.mem_iSup_of_mem (0 : ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, (R.span_covers_top _ (c_i_in_T R i)).1 _ (R.dec y).1]
    simp
  · refine Submodule.mem_iSup_of_mem (R.A i j) (Submodule.mem_iSup_of_mem (hA j) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j y
    rw [hc, mulVec_smul, ((R.span_covers_top _ (c_i_in_T R i)).2 j).1, alpha_c_equals_A_weight_decomposition_proximity, smul_comm]

end section_name_84

section section_name_40
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {K : Type} [Field K] [CharZero K]

theorem morphism_injectivity_on_eigenspace {e : sq_matrix n K} {e' : sq_matrix n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : analytic_path_structure L L' e e' ψ) :
    ∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0 := by
  obtain ⟨⟨he, -, directed_by_r, -, im_eq_neg_c_sq⟩, ⟨-, -, -, ⟨a', ha'⟩, -⟩, hpe, hr, hpa⟩ := hp
  let V : Submodule K (vec_2 n K) := LinearMap.ker ψ.mulVecLin ⊓ LinearMap.range e.mulVecLin
  have hV : V ≤ LinearMap.range e.mulVecLin := inf_le_right
  have hinv : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hy1, ⟨y', hy'⟩⟩ := hy
    have h_w_sigma_eq_one : ψ *ᵥ y = 0 := hy1
    have h_destructured_3 : e *ᵥ y' = y := hy'
    have h_remainder_9 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine ⟨?_, ⟨ad L K (e *ᵥ a) *ᵥ y', ?_⟩⟩
    · show ψ *ᵥ (ad L K (e *ᵥ a) *ᵥ y) = 0
      rw [mulVec_mulVec, hpa, ← mulVec_mulVec, h_w_sigma_eq_one, mulVec_zero]
    · show e *ᵥ (ad L K (e *ᵥ a) *ᵥ y') = ad L K (e *ᵥ a) *ᵥ y
      rw [← commuting_matrices_matVec (directed_by_r _ h_remainder_9), h_destructured_3]
  rcases im_eq_neg_c_sq V hV hinv with h0 | h1
  · intro a ha card_product_nonzero
    have : a ∈ V := ⟨card_product_nonzero, ⟨a, ha⟩⟩
    rw [h0] at this
    exact (Submodule.mem_bot K).1 this
  · exfalso
    have hψ : ψ = 0 := by
      refine mat_eq_of_matVec_eq fun y => ?_
      have : e *ᵥ y ∈ V := by rw [h1]; exact ⟨y, rfl⟩
      have h2 : ψ *ᵥ (e *ᵥ y) = 0 := this.1
      rw [← hpe, ← mulVec_mulVec, h2, zero_mulVec]
    have coroot_commutes_with_other_e : e' = 0 := by
      refine mat_eq_of_matVec_eq fun y => ?_
      have : e' *ᵥ y ∈ LinearMap.range e'.mulVecLin := ⟨y, rfl⟩
      rw [← hr, hψ] at this
      obtain ⟨x, hx⟩ := this
      have hx' : (0 : Matrix (Fin n') (Fin n) K) *ᵥ x = e' *ᵥ y := hx
      rw [zero_mulVec] at hx'
      rw [← hx', zero_mulVec]
    apply ha'
    rw [coroot_commutes_with_other_e, zero_mulVec, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, zero_mul]

end section_name_40

section section_name_42
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem sl2_eigenvalue_shift_by_E_power {H E : sq_matrix N K} (h_le_4 : H * E - E * H = (2 : K) • E) {v : vec_2 N K} {μ : K} (boolean_component_weight : H *ᵥ v = μ • v) :
    ∀ j : ℕ, H *ᵥ ((E ^ j) *ᵥ v) = (μ + 2 * j) • ((E ^ j) *ᵥ v) := by
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) h_le_4
    simp only [sub_mulVec, ← mulVec_mulVec, scalar_mul_matVec_commutes] at this
    exact sub_eq_iff_eq_add'.1 this
  intro j
  induction j with
  | zero => simpa using boolean_component_weight
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, B, ih, mulVec_smul, ← add_smul]
    congr 1; push_cast; ring

theorem sl2_F_action_on_E_power {H E F : sq_matrix N K} (hef : E * F - F * E = H) (h_le_4 : H * E - E * H = (2 : K) • E)
    {u : vec_2 N K} (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0) :
    ∀ j : ℕ, F *ᵥ ((E ^ (j + 1)) *ᵥ u) = (-(((j : K) + 1) * (lam + j))) • ((E ^ j) *ᵥ u) := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have split_factor := sl2_eigenvalue_shift_by_E_power h_le_4 hH
  have w_not_in_s : ∀ j : ℕ, (E ^ (j + 1)) *ᵥ u = E *ᵥ ((E ^ j) *ᵥ u) := fun j => by rw [pow_succ', ← mulVec_mulVec]
  intro j
  induction j with
  | zero =>
    rw [w_not_in_s]
    have := A u
    simp only [pow_zero, one_mulVec] at this ⊢
    rw [hF, mulVec_zero, hH] at this
    have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h2]; simp
  | succ j ih =>
    rw [w_not_in_s (j + 1)]
    have := A ((E ^ (j + 1)) *ᵥ u)
    rw [ih, mulVec_smul, ← w_not_in_s j, split_factor] at this
    have h2 : F *ᵥ (E *ᵥ ((E ^ (j + 1)) *ᵥ u)) = (-(((j : K) + 1) * (lam + j))) • ((E ^ (j + 1)) *ᵥ u) -
        (lam + 2 * ((j + 1 : ℕ) : K)) • ((E ^ (j + 1)) *ᵥ u) := by
      rw [this]; abel
    rw [h2, ← sub_smul]
    congr 1
    push_cast; ring

theorem sl2_E_nilpotency_on_eigenvector {H E : sq_matrix N K} (h_le_4 : H * E - E * H = (2 : K) • E) {v : vec_2 N K} (cons_le_sum_pairs : v ≠ 0) (μ : K)
    (boolean_component_weight : H *ᵥ v = μ • v) : ∃ k : ℕ, (E ^ k) *ᵥ v ≠ 0 ∧ E *ᵥ ((E ^ k) *ᵥ v) = 0 := by
  classical
  have hex : ∃ j, (E ^ j) *ᵥ v = 0 := by
    by_contra h
    push_neg at h
    exact no_infinite_weight_chain μ (fun j => (E ^ j) *ᵥ v) h (sl2_eigenvalue_shift_by_E_power h_le_4 boolean_component_weight)
  have hj0 : (E ^ Nat.find hex) *ᵥ v = 0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mulVec] at hj0
    exact cons_le_sum_pairs hj0
  refine ⟨Nat.find hex - 1, Nat.find_min hex (by omega), ?_⟩
  rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact hj0

theorem sl2_integer_weight_bound {H E F : sq_matrix N K} (hef : E * F - F * E = H) (h_le_4 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : vec_2 N K} (cons_le_sum_pairs : v ≠ 0) (μ : K) (boolean_component_weight : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ k + 1 ≤ N := by
  obtain ⟨k, transition_matrix_existence, from_membership⟩ := sl2_E_nilpotency_on_eigenvector h_le_4 cons_le_sum_pairs μ boolean_component_weight
  have split_factor : H *ᵥ ((E ^ k) *ᵥ v) = (μ + 2 * k) • ((E ^ k) *ᵥ v) := sl2_eigenvalue_shift_by_E_power h_le_4 boolean_component_weight k
  have h_linear_comb_eq_one : F * E - E * F = -H := by rw [← hef]; abel
  have commutator_eq_x : (-H) * F - F * (-H) = (2 : K) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg]
  have h_neg_mul_vec : (-H) *ᵥ ((E ^ k) *ᵥ v) = (-(μ + 2 * k)) • ((E ^ k) *ᵥ v) := by rw [neg_mulVec, split_factor, neg_smul]
  have c2 := sl2_F_action_on_E_power h_linear_comb_eq_one commutator_eq_x (-(μ + 2 * k)) h_neg_mul_vec from_membership
  obtain ⟨J, j_squared_eq_neg_one, hJ1⟩ := sl2_E_nilpotency_on_eigenvector commutator_eq_x transition_matrix_existence _ h_neg_mul_vec
  have one_le_j : (F ^ (J + 1)) *ᵥ ((E ^ k) *ᵥ v) = 0 := by rw [pow_succ', ← mulVec_mulVec]; exact hJ1
  have hc := c2 J
  rw [one_le_j, mulVec_zero] at hc
  have h_deg : ((J : K) + 1) * (-(μ + 2 * k) + J) = 0 := by
    have := (smul_eq_zero.1 hc.symm).resolve_right j_squared_eq_neg_one
    linear_combination -this
  have h_succ_ne_zero_2 : (J : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
  have hμ : μ = (J : K) - 2 * k := by
    have := (mul_eq_zero.1 h_deg).resolve_left h_succ_ne_zero_2
    linear_combination -this
  have hnz : ∀ j : Fin (J + 1), (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v) ≠ 0 := by
    intro j h0
    apply j_squared_eq_neg_one
    have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.1 j.2
    rw [show J = (J - j) + j by omega, pow_add, ← mulVec_mulVec, h0, mulVec_zero]
  have hli : LinearIndependent K (fun j : Fin (J + 1) => (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v)) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (-H))
      (fun j : Fin (J + 1) => -(μ + 2 * k) + 2 * (j : ℕ)) ?_ _ fun j => ?_
    · intro i j hij
      have : (2 : K) * (i : ℕ) = 2 * (j : ℕ) := by simpa using hij
      have := mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this
      exact Fin.ext (by exact_mod_cast this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, sl2_eigenvalue_shift_by_E_power commutator_eq_x h_neg_mul_vec]), hnz j⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  refine ⟨(J : ℤ) - 2 * k, by rw [hμ]; push_cast; ring, by omega⟩

theorem eigenvalue_integer_bound_weight_decomposition_proximity_3 {H E F : sq_matrix N K} (hef : E * F - F * E = H) (h_le_4 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : vec_2 N K} (cons_le_sum_pairs : v ≠ 0) (μ : K) (boolean_component_weight : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ |k| + 1 ≤ N := by
  obtain ⟨k, hk, from_membership⟩ := sl2_integer_weight_bound hef h_le_4 hhf cons_le_sum_pairs μ boolean_component_weight
  obtain ⟨k', hk', h_one_le_k⟩ := sl2_integer_weight_bound (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h_le_4, neg_smul])
    cons_le_sum_pairs (-μ) (by rw [neg_mulVec, boolean_component_weight, neg_smul])
  have : k' = -k := by
    have : ((k' : ℤ) : K) = ((-k : ℤ) : K) := by push_cast; rw [← hk', hk]
    exact_mod_cast this
  refine ⟨k, hk, ?_⟩
  rcases abs_cases k with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem multiset_sum_bounded_by_max {F : Type} [Field F] [CharZero F] (D : ℕ) (s : Multiset F) (h : ∀ ρ ∈ s, ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, s.sum = q ∧ q ≤ Multiset.card s * D ∧ ((4 : F) ∈ s → 4 ≤ q) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨q, hq, hq_remaining, hq4⟩ := ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)
    obtain ⟨t, h_theta_zero, rfl⟩ := h a (by simp)
    refine ⟨t + q, by rw [Multiset.sum_cons, hq]; push_cast; ring, ?_, ?_⟩
    · rw [Multiset.card_cons]
      calc t + q ≤ D + Multiset.card s * D := Nat.add_le_add h_theta_zero hq_remaining
        _ = (Multiset.card s + 1) * D := by ring
    · intro h4
      rcases Multiset.mem_cons.1 h4 with h4 | h4
      · have : t = 4 := by exact_mod_cast h4.symm
        omega
      · have := hq4 h4
        omega

theorem map_mulVec_commute_weight_decomposition_proximity_3 {F : Type} [Field F] (f : K →+* F) {M : ℕ} (S : sq_matrix M K) (v : vec_2 M K) :
    S.map f *ᵥ (f ∘ v) = f ∘ (S *ᵥ v) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem trace_integer_bound_weight_decomposition_proximity (S : sq_matrix N K) (D : ℕ)
    (hS : ∀ (ρ : AlgebraicClosure K) (v : vec_2 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, S.trace = q ∧ q ≤ N * D ∧ ((∃ v : vec_2 N K, v ≠ 0 ∧ S *ᵥ v = (4 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ ρ : AlgebraicClosure K, S'.charpoly.IsRoot ρ → ∃ v, v ≠ 0 ∧ S' *ᵥ v = ρ • v := by
    intro ρ hρ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hρ
    obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hρ
    refine ⟨v, cons_le_sum_pairs, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at boolean_component_weight
    rw [← boolean_component_weight]
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  have bounded_integral_power_and_root : ∀ ρ ∈ S'.charpoly.roots, ∃ t : ℕ, t ≤ D ∧ ρ = t := by
    intro ρ hρ
    obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := homogeneous_form_eval_diophantine_approximation_main_2 ρ ((Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero).1 hρ)
    exact hS ρ v cons_le_sum_pairs boolean_component_weight
  obtain ⟨q, hq, hq_remaining, hq4⟩ := multiset_sum_bounded_by_max D _ bounded_integral_power_and_root
  have hcard : Multiset.card S'.charpoly.roots = N := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have pred_trace : f S.trace = q := by
    rw [← hq, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [S', Matrix.trace, map_sum]
  refine ⟨q, f.injective (by rw [pred_trace, map_natCast]), by rw [← hcard]; exact hq_remaining, ?_⟩
  rintro ⟨v, cons_le_sum_pairs, boolean_component_weight⟩
  apply hq4
  have hv' : S' *ᵥ (f ∘ v) = (4 : AlgebraicClosure K) • (f ∘ v) := by
    rw [map_mulVec_commute_weight_decomposition_proximity_3, boolean_component_weight]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have kernel_nonzero : f ∘ v ≠ 0 := by
    intro h
    apply cons_le_sum_pairs
    funext i
    have := congrFun h i
    simpa using this
  rw [Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨f ∘ v, kernel_nonzero, ?_⟩
  rw [sub_mulVec, hv', sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, mulVec_diagonal]

theorem commutator_map_smul_weight_decomposition_proximity {F : Type} [Field F] (f : K →+* F) {A B C : sq_matrix N K} (c : K) (h : A * B - B * A = c • C) :
    A.map f * B.map f - B.map f * A.map f = f c • C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply, Matrix.smul_apply] using this

theorem commutator_map {F : Type} [Field F] (f : K →+* F) {A B C : sq_matrix N K} (h : A * B - B * A = C) :
    A.map f * B.map f - B.map f * A.map f = C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply] using this

theorem trace_H_squared_bound {H E F : sq_matrix N K} (hef : E * F - F * E = H) (h_le_4 : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) :
    ∃ q : ℕ, (H * H).trace = q ∧ q ≤ N ^ 3 ∧ ((∃ v : vec_2 N K, v ≠ 0 ∧ H *ᵥ v = (2 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  have t1 := commutator_map f hef
  have t2 := commutator_map_smul_weight_decomposition_proximity f 2 h_le_4
  have sum_bounded_by_next_growth := commutator_map_smul_weight_decomposition_proximity f (-2) hhf
  rw [map_ofNat] at t2
  rw [map_neg, map_ofNat] at sum_bounded_by_next_growth
  obtain ⟨q, hq, hq_remaining, hq4⟩ := trace_integer_bound_weight_decomposition_proximity (H * H) (N ^ 2) fun ρ v cons_le_sum_pairs boolean_component_weight => by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
    rw [Matrix.map_mul, ← mulVec_mulVec] at boolean_component_weight
    set height_bound_condition_valuation_equivalence_asymptotics := H.map f
    have key : ∃ μ : AlgebraicClosure K, (μ = σ ∨ μ = -σ) ∧ ∃ w, w ≠ 0 ∧ height_bound_condition_valuation_equivalence_asymptotics *ᵥ w = μ • w := by
      by_cases hw : height_bound_condition_valuation_equivalence_asymptotics *ᵥ v + σ • v = 0
      · refine ⟨-σ, Or.inr rfl, v, cons_le_sum_pairs, ?_⟩
        rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hw
      · refine ⟨σ, Or.inl rfl, _, hw, ?_⟩
        rw [mulVec_add, mulVec_smul, boolean_component_weight, ← hσ, smul_add, smul_smul, pow_two, add_comm]
    obtain ⟨μ, hμ, w, hw0, hw⟩ := key
    obtain ⟨k, hk, from_membership⟩ := eigenvalue_integer_bound_weight_decomposition_proximity_3 t1 t2 sum_bounded_by_next_growth hw0 μ hw
    refine ⟨k.natAbs ^ 2, ?_, ?_⟩
    · have h0 : (k.natAbs : ℤ) + 1 ≤ N := by rw [Int.natCast_natAbs]; exact from_membership
      have : k.natAbs + 1 ≤ N := by exact_mod_cast h0
      calc k.natAbs ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = N ^ 2 := rfl
    · rw [← hσ]
      have : σ ^ 2 = μ ^ 2 := by rcases hμ with h | h <;> rw [h]; ring
      rw [this, hk]
      have h1 : ((k.natAbs : ℕ) : AlgebraicClosure K) = ((|k| : ℤ) : AlgebraicClosure K) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
      rw [Nat.cast_pow, h1, ← Int.cast_pow, ← Int.cast_pow, sq_abs]
  refine ⟨q, hq, by calc q ≤ N * N ^ 2 := hq_remaining
      _ = N ^ 3 := by ring, ?_⟩
  rintro ⟨v, cons_le_sum_pairs, boolean_component_weight⟩
  exact hq4 ⟨v, cons_le_sum_pairs, by rw [← mulVec_mulVec, boolean_component_weight, mulVec_smul, boolean_component_weight, smul_smul]; norm_num⟩

end section_name_42

section section_name_112
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {K : Type} [Field K] [CharZero K]

def pullback_bilinear_form (L' : structure_alt_jac n') (ψ : Matrix (Fin n') (Fin n) K) (a b : vec_2 n K) : K :=
  (ψ *ᵥ a) ⬝ᵥ transpose_relation L' K *ᵥ (ψ *ᵥ b)
def ad_trace_form (L : structure_alt_jac n) (e : sq_matrix n K) (a b : vec_2 n K) : K := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
def combined_bilinear_expr (L : structure_alt_jac n) (L' : structure_alt_jac n') (e : sq_matrix n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : vec_2 n K) : K :=
  (q : K) * pullback_bilinear_form L' ψ a b - (q' : K) * ad_trace_form L e a b

def combined_bilinear_linear_map (L : structure_alt_jac n) (L' : structure_alt_jac n') (e : sq_matrix n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (b : vec_2 n K) :
    vec_2 n K →ₗ[K] K where
  toFun a := combined_bilinear_expr L L' e ψ q q' a b
  map_add' x y := by
    simp only [combined_bilinear_expr, pullback_bilinear_form, ad_trace_form, mulVec_add, add_dotProduct, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, add_mul, Matrix.trace_add]
    ring
  map_smul' c x := by
    simp only [combined_bilinear_expr, pullback_bilinear_form, ad_trace_form, mulVec_smul, smul_dotProduct, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem combined_expr_swap_args (e : sq_matrix n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : vec_2 n K) :
    combined_bilinear_linear_map L L' e ψ q q' b a = combined_bilinear_expr L L' e ψ q q' a b := rfl

theorem combined_expr_antisymmetry {e : sq_matrix n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e)
    (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hpa : ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ) (q q' : ℕ) (x y b : vec_2 n K) :
    combined_bilinear_expr L L' e ψ q q' (ad L K (e *ᵥ x) *ᵥ y) b = -combined_bilinear_expr L L' e ψ q q' y (ad L K (e *ᵥ x) *ᵥ b) := by
  have h1 : ∀ z, ψ *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L' K (ψ *ᵥ x) *ᵥ (ψ *ᵥ z) := fun z => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := directed_by_r _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (commuting_matrices_matVec hX z).symm
  have i_two_ge_one : pullback_bilinear_form L' ψ (ad L K (e *ᵥ x) *ᵥ y) b = -pullback_bilinear_form L' ψ y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [pullback_bilinear_form]
    rw [h1, h1, almost_complex_lattice_automorphic.L.ad_skew_orthogonality]
  have inv_gamma_mul_eq_one : ad_trace_form L e (ad L K (e *ᵥ x) *ᵥ y) b = -ad_trace_form L e y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [ad_trace_form]
    rw [h2, h2, almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties, almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties]
    set X := ad L K (e *ᵥ x)
    set Y := ad L K (e *ᵥ y)
    set Z := ad L K (e *ᵥ b)
    have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
      rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [key]; ring
  simp only [combined_bilinear_expr]
  rw [i_two_ge_one, inv_gamma_mul_eq_one]; ring

theorem combined_expr_symmetric {e : sq_matrix n K} (ψ : Matrix (Fin n') (Fin n) K) (he : e * e = e)
    (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (q q' : ℕ) (a b : vec_2 n K) :
    combined_bilinear_expr L L' e ψ q q' a b = combined_bilinear_expr L L' e ψ q q' b a := by
  have hA := directed_by_r _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  have s2 : ad_trace_form L e a b = ad_trace_form L e b a := by
    simp only [ad_trace_form]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]
  have s1 : pullback_bilinear_form L' ψ a b = pullback_bilinear_form L' ψ b a := almost_complex_lattice_automorphic.L.dot_product_symmetry _ _
  simp only [combined_bilinear_expr]; rw [s1, s2]

theorem combined_expr_idempotent_invariance {e : sq_matrix n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e) (hpe : ψ * e = ψ) (q q' : ℕ)
    (a b : vec_2 n K) : combined_bilinear_expr L L' e ψ q q' (e *ᵥ a) b = combined_bilinear_expr L L' e ψ q q' a b := by
  have h1 : ψ *ᵥ (e *ᵥ a) = ψ *ᵥ a := by rw [mulVec_mulVec, hpe]
  have h2 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
  simp only [combined_bilinear_expr, pullback_bilinear_form, ad_trace_form]
  rw [h1, h2]

theorem combined_expr_zero_right {e : sq_matrix n K} (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a : vec_2 n K) :
    combined_bilinear_expr L L' e ψ q q' a 0 = 0 := by
  simp [combined_bilinear_expr, pullback_bilinear_form, ad_trace_form, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie]

theorem cubic_polynomial_eigenvector_action {N : ℕ} (S : sq_matrix N K) (x w : vec_2 N K) (a : K) (h1 : S *ᵥ x = a • w) (h2 : S *ᵥ w = a • w) :
    (S * S * S - (5 : K) • (S * S) + (4 : K) • S) *ᵥ x = (a * (a * a) - 5 * (a * a) + 4 * a) • w := by
  have e1 : S *ᵥ (S *ᵥ x) = (a * a) • w := by rw [h1, mulVec_smul, h2, smul_smul]
  have e2 : S *ᵥ (S *ᵥ (S *ᵥ x)) = (a * (a * a)) • w := by rw [e1, mulVec_smul, h2, smul_smul, mul_assoc]
  simp only [add_mulVec, sub_mulVec, scalar_mul_matVec_commutes, ← mulVec_mulVec]
  rw [e2, e1, h1]
  simp only [smul_smul, add_smul, sub_smul]

theorem eigenvalues_in_zero_one_two_three_four {N : ℕ} (S : sq_matrix N K) (hP : S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0) :
    ∀ (ρ : AlgebraicClosure K) (v : vec_2 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ 4 ∧ ρ = t := by
  intro ρ v cons_le_sum_pairs boolean_component_weight
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have hP' : S' * S' * S' - (5 : AlgebraicClosure K) • (S' * S') + (4 : AlgebraicClosure K) • S' = 0 := by
    ext i j
    have := congrArg (fun M => f (M i j)) hP
    simpa [S', Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, map_ofNat] using this
  have := cubic_polynomial_eigenvector_action S' v v ρ boolean_component_weight boolean_component_weight
  rw [hP', zero_mulVec] at this
  have hr := (smul_eq_zero.1 this.symm).resolve_right cons_le_sum_pairs
  have h3 : ρ * ((ρ - 1) * (ρ - 4)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h3 with h | h
  · exact ⟨0, by norm_num, by simp [h]⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨4, le_refl _, by simp [sub_eq_zero.1 h]⟩

end section_name_112

section section_name_91
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (vec_2 n K)}
  (R : weight_space_structure L T)

theorem adjacency_matrix_entry_bound {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (group_action_jet_smoothness : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.star_pair_index i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) : -2 ≤ R.A i j ∧ R.A i j ≤ 2 := by
  by_cases h1 : j = i
  · subst h1; rw [matrix_diagonal_entry_equals_two]; norm_num
  by_cases h2 : j = R.star_pair_index i
  · subst h2; rw [matrix_coefficient_at_w_equals_neg_two]; norm_num
  have := matrix_coefficient_bound_weight_decomposition_proximity R he directed_by_r hT group_action_jet_smoothness hi j h1 h2
  rw [abs_le] at this
  constructor <;> omega

theorem nonzero_ad_implies_fixed_basis_vector {e : sq_matrix n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hnab : ∃ a, ad L K (e *ᵥ a) * e ≠ 0) : ∃ i, e *ᵥ R.z i = R.z i := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha⟩ := hnab
  apply ha
  have hy : ∀ y, e *ᵥ y ∈ T := by
    intro y
    have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd]
    refine Submodule.add_mem _ (e_maps_T_to_T R hT (R.dec y).1) (Submodule.sum_mem _ fun j _ => ?_)
    obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j y
    rw [hc, mulVec_smul, (idempotent_eacts_on_z_as_zero_or_one R he hT j).resolve_left (h j), smul_zero]
    exact Submodule.zero_mem _
  refine matVec_eq_of_eq_on_all fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  exact (R.span_covers_top _ (hy a)).1 _ (hy y)

theorem local_construction_from_fixed_basis_vector {e : sq_matrix n K} (he : e * e = e) (directed_by_r : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (group_action_jet_smoothness : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.star_pair_index i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    let S := ad L K (R.c i) * ad L K (R.c i) * e
    S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0 := by
  intro S
  have hS : ∀ x, S *ᵥ x = ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ (e *ᵥ x)) := fun x => by
    simp only [S, ← mulVec_mulVec]
  have h_house_bound_13 : ∀ x, S *ᵥ (e *ᵥ x) = S *ᵥ x := fun x => by
    rw [hS, hS]
    have h2 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
    rw [h2]
  refine matVec_eq_of_eq_on_all fun y => ?_
  rw [zero_mulVec]
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy, mulVec_add, mulVec_sum]
  have ht : S *ᵥ (y - ∑ j, R.π j *ᵥ y) = (0 : K) • (y - ∑ j, R.π j *ᵥ y) := by
    rw [hS, (R.span_covers_top _ (c_i_in_T R i)).1 _ (e_maps_T_to_T R hT (R.dec y).1), mulVec_zero, zero_smul]
  rw [cubic_polynomial_eigenvector_action S _ _ 0 ht ht]
  simp only [mul_zero, sub_zero, add_zero, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j y
  rw [hc, mulVec_smul]
  have z_decomposition : ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • R.z j := by
    rw [((R.span_covers_top _ (c_i_in_T R i)).2 j).1, mulVec_smul, ((R.span_covers_top _ (c_i_in_T R i)).2 j).1, smul_smul, alpha_c_equals_A_weight_decomposition_proximity]
  have h1 : S *ᵥ R.z j = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by
    rw [hS]
    rcases idempotent_eacts_on_z_as_zero_or_one R he hT j with hj | hj
    · rw [hj, z_decomposition]
    · rw [hj, mulVec_zero, mulVec_zero, smul_zero]
  have h2 : S *ᵥ (e *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by rw [h_house_bound_13, h1]
  rw [cubic_polynomial_eigenvector_action S _ _ _ h1 h2]
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := adjacency_matrix_entry_bound R he directed_by_r hT group_action_jet_smoothness hi j
  have hA : (R.A i j * R.A i j) * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) - 5 * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) +
      4 * (R.A i j * R.A i j) = 0 := by
    interval_cases (R.A i j) <;> norm_num
  have hA' : ((R.A i j : K) * R.A i j) * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) -
      5 * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) + 4 * ((R.A i j : K) * R.A i j) = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hA
  rw [hA', zero_smul, smul_zero]

theorem trace_form_scaling_existence {e : sq_matrix n K} {e' : sq_matrix n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : analytic_path_structure L L' e e' ψ) (group_action_jet_smoothness : R.bounded_by_s_class e) :
    ∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ transpose_relation L' K *ᵥ ψ *ᵥ b =
      q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := by
  have hinj := morphism_injectivity_on_eigenspace hp
  obtain ⟨⟨he, -, directed_by_r, hnab, im_eq_neg_c_sq⟩, -, hpe, -, hpa⟩ := hp
  obtain ⟨hT, lower_bound_d, -⟩ := group_action_jet_smoothness
  obtain ⟨i, hi⟩ := nonzero_ad_implies_fixed_basis_vector R he hT hnab
  have hng := e_fixes_dual_z R he directed_by_r hT hi
  have valued_unique_under_divisibility := e_fixes_coroot R he directed_by_r hT hi
  have hψ : ∀ a, e *ᵥ a = a → ∀ y, ψ *ᵥ (ad L K a *ᵥ y) = ad L' K (ψ *ᵥ a) *ᵥ (ψ *ᵥ y) := by
    intro a ha y
    have := hpa a
    rw [ha] at this
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
  have norm_inv_two_complex_le_one : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.span_covers_top _ (c_i_in_T R i)).2 i).1, alpha_at_c_equals_two]
  obtain ⟨q, hq, hqb, hq4⟩ := trace_integer_bound_weight_decomposition_proximity (ad L K (R.c i) * ad L K (R.c i) * e) 4
    (eigenvalues_in_zero_one_two_three_four _ (local_construction_from_fixed_basis_vector R he directed_by_r hT lower_bound_d hi))
  have log_height_bound_7 : 4 ≤ q := hq4 ⟨R.z i, z_i_nonzero R i, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hi, norm_inv_two_complex_le_one, mulVec_smul, norm_inv_two_complex_le_one, smul_smul]; norm_num⟩
  have hpc : ψ *ᵥ R.c i = ad L' K (ψ *ᵥ R.z i) *ᵥ (ψ *ᵥ R.z (R.star_pair_index i)) := hψ _ hi _
  have u1 : ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.z (R.star_pair_index i)) - ad L' K (ψ *ᵥ R.z (R.star_pair_index i)) * ad L' K (ψ *ᵥ R.z i) =
      ad L' K (ψ *ᵥ R.c i) := by rw [hpc, almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties]
  have double_submodule_via_product : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z i) - ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.c i) =
      (2 : K) • ad L' K (ψ *ᵥ R.z i) := by
    rw [← almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties, ← hψ _ valued_unique_under_divisibility, norm_inv_two_complex_le_one, mulVec_smul, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds]
  have triple_product_of_t_minus_one_is_zero : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z (R.star_pair_index i)) - ad L' K (ψ *ᵥ R.z (R.star_pair_index i)) * ad L' K (ψ *ᵥ R.c i) =
      (-2 : K) • ad L' K (ψ *ᵥ R.z (R.star_pair_index i)) := by
    rw [← almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties, ← hψ _ valued_unique_under_divisibility, ((R.span_covers_top _ (c_i_in_T R i)).2 (R.star_pair_index i)).1, ((R.span_covers_top _ (c_i_in_T R i)).2 i).2, alpha_at_c_equals_two,
      mulVec_smul, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds]
  obtain ⟨q', hq', h_bounded_height_iter, h_trace_bound⟩ := trace_H_squared_bound u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero
  have h_q_prime_ge_four : 4 ≤ q' := h_trace_bound ⟨ψ *ᵥ R.z i, fun h => z_i_nonzero R i (hinj _ hi h), by
    rw [← hψ _ valued_unique_under_divisibility, norm_inv_two_complex_le_one, mulVec_smul]⟩
  refine ⟨q, q', by omega, by omega, by omega, h_bounded_height_iter, ?_⟩
  have hcc : combined_bilinear_expr L L' e ψ q q' (R.c i) (R.c i) = 0 := by
    simp only [combined_bilinear_expr, pullback_bilinear_form, ad_trace_form]
    rw [almost_complex_lattice_automorphic.L.ad_trace_bilinear_form, hq', valued_unique_under_divisibility, hq]; ring
  have has_deriv_at_inverse := combined_expr_antisymmetry (L' := L') he directed_by_r hpa q q'
  have h_symmetric_expr := combined_expr_symmetric (L' := L') ψ he directed_by_r q q'
  have euler_homogeneous_identity_homogeneous_polynomial_identities_and : ∀ (c : K) a b, combined_bilinear_expr L L' e ψ q q' (c • a) b = c * combined_bilinear_expr L L' e ψ q q' a b := fun c a b => by
    rw [← combined_expr_swap_args, map_smul, combined_expr_swap_args, smul_eq_mul]
  have h_bilinear_smul : ∀ (c : K) a b, combined_bilinear_expr L L' e ψ q q' a (c • b) = c * combined_bilinear_expr L L' e ψ q q' a b := fun c a b => by
    rw [h_symmetric_expr, euler_homogeneous_identity_homogeneous_polynomial_identities_and, h_symmetric_expr]
  have mk_derivative_from_leibniz : ∀ b, combined_bilinear_expr L L' e ψ q q' 0 b = 0 := fun b => by rw [← combined_expr_swap_args, map_zero]
  have local_cont_diff_congruence : ∀ a b, combined_bilinear_expr L L' e ψ q q' a (e *ᵥ b) = combined_bilinear_expr L L' e ψ q q' a b := fun a b => by
    rw [h_symmetric_expr, combined_expr_idempotent_invariance he hpe, h_symmetric_expr]
  have hzs : ∀ s ∈ T, combined_bilinear_expr L L' e ψ q q' (R.z i) s = 0 := by
    intro s hs
    have h := has_deriv_at_inverse (R.c i) (R.z i) s
    rw [valued_unique_under_divisibility, norm_inv_two_complex_le_one, (R.span_covers_top _ (c_i_in_T R i)).1 s hs, combined_expr_zero_right, neg_zero, euler_homogeneous_identity_homogeneous_polynomial_identities_and] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have h_z_eq_neg_sum : combined_bilinear_expr L L' e ψ q q' (R.z i) (R.z (R.star_pair_index i)) = 0 := by
    have h := has_deriv_at_inverse (R.z i) (R.z (R.star_pair_index i)) (R.c i)
    have e0 : ad L K (R.z i) *ᵥ R.z (R.star_pair_index i) = R.c i := rfl
    have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by
      rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, norm_inv_two_complex_le_one, neg_smul]
    rw [hi, e0, hcc, e1, h_symmetric_expr, euler_homogeneous_identity_homogeneous_polynomial_identities_and] at h
    have h2 : (2 : K) * combined_bilinear_expr L L' e ψ q q' (R.z i) (R.z (R.star_pair_index i)) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have h_val_cj_eq_cprime : ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.star_pair_index i → combined_bilinear_expr L L' e ψ q q' (R.z i) (R.z j) = 0 := by
    intro j hj hj2
    have : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.star_pair_index i) fun s hs => by rw [((R.span_covers_top s hs).2 i).2]; linear_combination hc s hs)
    obtain ⟨s, hs, kernel_nonzero⟩ := this
    have hs' := e_maps_T_to_T R hT hs
    have h := has_deriv_at_inverse s (R.z i) (R.z j)
    rw [((R.span_covers_top _ hs').2 i).1, ((R.span_covers_top _ hs').2 j).1, alpha_invariant_under_e R directed_by_r hT hi hs, alpha_invariant_under_e R directed_by_r hT hj hs, euler_homogeneous_identity_homogeneous_polynomial_identities_and, h_bilinear_smul] at h
    have h2 : (R.α i s + R.α j s) * combined_bilinear_expr L L' e ψ q q' (R.z i) (R.z j) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left kernel_nonzero
  have h_covering_property_2 : ∀ b, combined_bilinear_expr L L' e ψ q q' (R.z i) b = 0 := by
    intro b
    rw [← local_cont_diff_congruence, h_symmetric_expr]
    have hd : e *ᵥ b = e *ᵥ (b - ∑ j, R.π j *ᵥ b) + ∑ j, e *ᵥ (R.π j *ᵥ b) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd, ← combined_expr_swap_args, map_add, map_sum, combined_expr_swap_args, h_symmetric_expr, hzs _ (e_maps_T_to_T R hT (R.dec b).1), zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [combined_expr_swap_args]
    obtain ⟨c, hc⟩ := pi_k_image_is_scalar_z R j b
    rw [hc, mulVec_smul, euler_homogeneous_identity_homogeneous_polynomial_identities_and]
    rcases idempotent_eacts_on_z_as_zero_or_one R he hT j with hj | hj
    · rw [hj, h_symmetric_expr]
      by_cases hj2 : j = R.star_pair_index i
      · subst hj2; rw [h_z_eq_neg_sum, mul_zero]
      · rw [h_val_cj_eq_cprime j hj hj2, mul_zero]
    · rw [hj, mk_derivative_from_leibniz, mul_zero]
  let V : Submodule K (vec_2 n K) := LinearMap.range e.mulVecLin ⊓ ⨅ b, LinearMap.ker (combined_bilinear_linear_map L L' e ψ q q' b)
  have h_not_in_var_set : ∀ y, y ∈ V ↔ e *ᵥ y = y ∧ ∀ b, combined_bilinear_expr L L' e ψ q q' y b = 0 := by
    intro y
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range,
      Matrix.mulVecLin_apply, combined_expr_swap_args]
    constructor
    · rintro ⟨⟨y', hy'⟩, h⟩
      exact ⟨by rw [← hy', mulVec_mulVec, he], h⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨y, h1⟩, h⟩
  have h_approx_bound_13 : V ≤ LinearMap.range e.mulVecLin := inf_le_left
  have inv_mul_ne_zero : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨h_vanishing_7, hD⟩ := (h_not_in_var_set y).1 hy
    have h_remainder_9 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine (h_not_in_var_set _).2 ⟨by rw [← commuting_matrices_matVec (directed_by_r _ h_remainder_9) y, h_vanishing_7], fun b => ?_⟩
    rw [has_deriv_at_inverse, hD, neg_zero]
  have h_z_i_in_v : R.z i ∈ V := (h_not_in_var_set _).2 ⟨hi, h_covering_property_2⟩
  rcases im_eq_neg_c_sq V h_approx_bound_13 inv_mul_ne_zero with h0 | h1
  · exfalso
    rw [h0] at h_z_i_in_v
    exact z_i_nonzero R i ((Submodule.mem_bot K).1 h_z_i_in_v)
  · intro a b
    have : e *ᵥ a ∈ V := by rw [h1]; exact ⟨a, rfl⟩
    have h2 := ((h_not_in_var_set _).1 this).2 b
    rw [combined_expr_idempotent_invariance he hpe] at h2
    exact sub_eq_zero.1 h2

theorem main_theorem_nondegenerate_trace_formula : main_theorem_statement_weight_decomposition_proximity := by
  intro n n' L L' K _ _ T R e e' ψ _ _ hp group_action_jet_smoothness
  have hp' := hp
  have hsl' := group_action_jet_smoothness
  obtain ⟨hT, lower_bound_d, -⟩ := hsl'
  obtain ⟨⟨he, -, directed_by_r, -, -⟩, -, -, -, -⟩ := hp'
  exact ⟨morphism_injectivity_on_eigenspace hp, trace_form_scaling_existence R hp group_action_jet_smoothness, fun s hs => e_maps_T_to_T R hT hs, fun i => ⟨idempotent_eacts_on_z_as_zero_or_one R he hT i,
    idempotent_annihilates_zi_adjoint R he directed_by_r hT lower_bound_d i, fun hi => ⟨e_fixes_dual_z R he directed_by_r hT hi, c_i_is_weight_two_element R he directed_by_r hT lower_bound_d hi,
      fun j h1 h2 => matrix_coefficient_bound_weight_decomposition_proximity R he directed_by_r hT lower_bound_d hi j h1 h2⟩⟩⟩

end section_name_91

end almost_complex_lattice_automorphic.weight_decomposition_proximity
