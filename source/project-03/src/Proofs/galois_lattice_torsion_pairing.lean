import Proofs.pairing_antisymmetry_sigma_decomp
import Proofs.dual_paired_basis
import Proofs.block_diagonal_sigma_decomp

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M : intermediate_field_Q_galois_stabilizer_arithmetic} {A B C : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev with_gamma_self_bound (n : Type) : Type := Σ _ : Fin 8, n

def integrality_condition_galois_lattice_torsion (L : AddSubgroup (pair_of_rational_vectors n)) (a : pair_of_rational_vectors n) : Prop := ∀ b ∈ L, ∃ z : ℤ, alternating_dot_product a b = z

structure isometry_structure (L : AddSubgroup (pair_of_rational_vectors n)) (T : pair_of_rational_vectors (with_gamma_self_bound n) ≃ₗ[ℚ] pair_of_rational_vectors (with_gamma_self_bound n)) (l : ℕ) : Prop where
  sp : ∀ a b, alternating_dot_product (T a) (T b) = alternating_dot_product a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, frobenius_complement_map i (T a) ∈ L) → a ∈ integer_lattice_vanishing_ideal_cone_geometry _
  up : ∀ a ∈ integer_lattice_vanishing_ideal_cone_geometry _, ∀ i, l • frobenius_complement_map i (T a) ∈ L
  keep : ∀ y : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n, (∀ a ∈ L, y a ∈ L) → (∀ a, integrality_condition_galois_lattice_torsion L a → integrality_condition_galois_lattice_torsion L (y a)) →
    ∀ a ∈ integer_lattice_vanishing_ideal_cone_geometry _, T.symm (block_diagonal_linear_map_sigma_decomposition_and_lattice (fun _ : Fin 8 => y) (T a)) ∈ integer_lattice_vanishing_ideal_cone_geometry _

def integer_subgroup_of_rat : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def dual_subgroup (L : AddSubgroup (pair_of_rational_vectors n)) : AddSubgroup (pair_of_rational_vectors n) where
  carrier := {a | ∀ b ∈ L, bilinear_form_on_finite_type n a b ∈ integer_subgroup_of_rat}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def matrix_linear_map_galois_lattice_torsion (A : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → pair_of_rational_vectors n) →ₗ[ℚ] Fin 4 → pair_of_rational_vectors n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def coordinate_pairing : (Fin 4 → pair_of_rational_vectors n) →ₗ[ℚ] (Fin 4 → pair_of_rational_vectors n) →ₗ[ℚ] ℚ :=
  ∑ i, (bilinear_form_on_finite_type n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
set_option linter.unusedSectionVars false
variable {G G' : AddSubgroup (pair_of_rational_vectors n)} {u v : Fin 4 → pair_of_rational_vectors n}

theorem matrix_linear_map_apply_galois_lattice_torsion (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → pair_of_rational_vectors n) (i) :
    matrix_linear_map_galois_lattice_torsion A u i = ∑ j, A i j • u j := by
  simp [matrix_linear_map_galois_lattice_torsion]

theorem coordinate_pairing_expand (u v : Fin 4 → pair_of_rational_vectors n) : coordinate_pairing u v = ∑ i, bilinear_form_on_finite_type n (u i) (v i) := by
  simp [coordinate_pairing]

theorem coordinate_pairing_antisymmetric (u v : Fin 4 → pair_of_rational_vectors n) : coordinate_pairing u v = -coordinate_pairing v u := by
  rw [coordinate_pairing_expand, coordinate_pairing_expand, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => bilinear_form_is_alternating _ _

theorem pairing_adjoint (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → pair_of_rational_vectors n) :
    coordinate_pairing u (matrix_linear_map_galois_lattice_torsion A v) = coordinate_pairing (matrix_linear_map_galois_lattice_torsion Aᵀ u) v := by
  simp only [coordinate_pairing_expand, matrix_linear_map_apply_galois_lattice_torsion, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem matrix_inverse_action {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (h : A * A' = s • 1)
    (u : Fin 4 → pair_of_rational_vectors n) : matrix_linear_map_galois_lattice_torsion A (matrix_linear_map_galois_lattice_torsion A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [matrix_linear_map_apply_galois_lattice_torsion, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem matrix_preserves_subgroup (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) : matrix_linear_map_galois_lattice_torsion A u i ∈ G :=
  matrix_linear_map_apply_galois_lattice_torsion A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem dual_pairing_is_integer (h : ∀ i, u i ∈ dual_subgroup G) (h' : ∀ i, v i ∈ G) : coordinate_pairing u v ∈ integer_subgroup_of_rat :=
  coordinate_pairing_expand u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem pair_in_set_under_membership (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ dual_subgroup G) : coordinate_pairing u v ∈ integer_subgroup_of_rat :=
  coordinate_pairing_antisymmetric u v ▸ neg_mem (dual_pairing_is_integer h' h)

theorem component_in_closure_of_pair (h : ∀ v : Fin 4 → pair_of_rational_vectors n, (∀ i, v i ∈ G) → coordinate_pairing u v ∈ integer_subgroup_of_rat) (i) : u i ∈ dual_subgroup G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [coordinate_pairing_expand, Finset.sum_eq_single i (fun j _ c => by rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem scalar_mult_preserves_membership_galois_lattice_torsion {m : ℕ} (k : ∀ a ∈ integer_lattice_vanishing_ideal_cone_geometry n, m • a ∈ G) {a : pair_of_rational_vectors n} (h : a ∈ dual_subgroup G) : m • a ∈ integer_lattice_vanishing_ideal_cone_geometry n :=
  integrality_criterion_sigma_decomposition_and_lattice fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [bilinear_form_agreement_sigma_decomposition_and_lattice, map_nsmul]
    exact this

theorem double_closure_implies_membership (h : G ≤ integer_lattice_vanishing_ideal_cone_geometry n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ integer_lattice_vanishing_ideal_cone_geometry n, m • a ∈ G) {x : pair_of_rational_vectors n}
    (q : x ∈ dual_subgroup (dual_subgroup G)) : x ∈ G := by
  have c : ∀ y : pair_of_rational_vectors n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := subgroup_membership_criterion m0 (Q := G.comap (nsmulAddMonoidHom m)) k (x := (m : ℚ)⁻¹ • x)
    (by rw [c]; exact integrality_criterion_sigma_decomposition_and_lattice fun b p => q b fun a r => bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [bilinear_form_agreement_sigma_decomposition_and_lattice, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [bilinear_form_agreement_sigma_decomposition_and_lattice, map_smul]
      exact this
  exact c x ▸ this

theorem matrix_pair_bilinear_form_equiv (h : G ≤ integer_lattice_vanishing_ideal_cone_geometry n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ integer_lattice_vanishing_ideal_cone_geometry n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → pair_of_rational_vectors n) :
    ((∀ i, u i ∈ dual_subgroup G) ∧ ∀ i, (v - matrix_linear_map_galois_lattice_torsion A u) i ∈ G) ↔ ∀ u' v' : Fin 4 → pair_of_rational_vectors n,
      (∀ i, u' i ∈ dual_subgroup G) → (∀ i, (v' - matrix_linear_map_galois_lattice_torsion A u') i ∈ G) → coordinate_pairing u u' + coordinate_pairing v v' ∈ integer_subgroup_of_rat := by
  have le : G ≤ dual_subgroup G := fun a p b q => bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice (h p) (h q)
  have iso : ∀ u v : Fin 4 → pair_of_rational_vectors n, (∀ i, u i ∈ dual_subgroup G) → (∀ i, (v - matrix_linear_map_galois_lattice_torsion A u) i ∈ G) →
      ∀ u' v' : Fin 4 → pair_of_rational_vectors n, (∀ i, u' i ∈ dual_subgroup G) → (∀ i, (v' - matrix_linear_map_galois_lattice_torsion A u') i ∈ G) →
        coordinate_pairing u u' + coordinate_pairing v v' ∈ integer_subgroup_of_rat := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = matrix_linear_map_galois_lattice_torsion A u + w := ⟨v - matrix_linear_map_galois_lattice_torsion A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = matrix_linear_map_galois_lattice_torsion A u' + w' := ⟨v' - matrix_linear_map_galois_lattice_torsion A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : coordinate_pairing (m • u) (m • u') ∈ integer_subgroup_of_rat :=
      coordinate_pairing_expand (m • u) (m • u') ▸ sum_mem fun i _ => bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice (scalar_mult_preserves_membership_galois_lattice_torsion k (p i)) (scalar_mult_preserves_membership_galois_lattice_torsion k (p' i))
    have b₂ := dual_pairing_is_integer (matrix_preserves_subgroup A p) q'
    have b₃ := pair_in_set_under_membership q (matrix_preserves_subgroup A p')
    have b₄ := dual_pairing_is_integer (fun i => le (q i)) q'
    have h_b3_prop : coordinate_pairing (matrix_linear_map_galois_lattice_torsion A u) (matrix_linear_map_galois_lattice_torsion A u') = s * coordinate_pairing u u' := by
      rw [pairing_adjoint, matrix_inverse_action a₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, h_b3_prop]
    simp only [nsmul_eq_mul]
    linear_combination coordinate_pairing u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := component_in_closure_of_pair (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (matrix_preserves_subgroup A q i)
  have option_elim_selector := component_in_closure_of_pair (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have power_2 : ∀ i, (v - matrix_linear_map_galois_lattice_torsion A u) i ∈ dual_subgroup G := fun i => sub_mem (option_elim_selector i) (matrix_preserves_subgroup A pu i)
  have pt := component_in_closure_of_pair (u := matrix_linear_map_galois_lattice_torsion Aᵀ (v - matrix_linear_map_galois_lattice_torsion A u)) (G := dual_subgroup G) fun x q => by
    have z : ∀ y : Fin 4 → pair_of_rational_vectors n, ∀ i, (matrix_linear_map_galois_lattice_torsion A y - matrix_linear_map_galois_lattice_torsion A y) i ∈ G := fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub, pairing_adjoint] at this
  have := matrix_preserves_subgroup A (fun i => double_closure_implies_membership h m0 k (pt i)) i
  rw [matrix_inverse_action a₁] at this
  have := sub_mem (k _ (scalar_mult_preserves_membership_galois_lattice_torsion k (power_2 i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e, add_sub_cancel_left,
    one_smul] at this

theorem exists_matrix_with_norm_condition {m : ℕ} (m0 : m ≠ 0) : ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
