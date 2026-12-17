import Proofs.integer_matrix_mod_equivalence

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

theorem common_denominator_exists_lie_ideal_classification_and_cocycle {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem clear_denominator_for_vector (A : real_matrix g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : real_matrix g ℤ, int_to_rat_matrix B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := common_denominator_exists_lie_ideal_classification_and_cocycle fun p : fin_g_coproduct g × fin_g_coproduct g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem intEmbed_injective {A B : real_matrix g ℤ} (h : int_to_rat_matrix A = int_to_rat_matrix B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem int_to_rat_add (A B : real_matrix g ℤ) : int_to_rat_matrix (A + B) = int_to_rat_matrix A + int_to_rat_matrix B := by ext i j; simp [int_to_rat_matrix]
theorem int_to_rat_sub (A B : real_matrix g ℤ) : int_to_rat_matrix (A - B) = int_to_rat_matrix A - int_to_rat_matrix B := by ext i j; simp [int_to_rat_matrix]
theorem int_to_rat_smul (n : ℤ) (A : real_matrix g ℤ) : int_to_rat_matrix (n • A) = (n : ℚ) • int_to_rat_matrix A := by
  ext i j; simp only [int_to_rat_matrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem embedding_finite_sum {ι : Type} (s : Finset ι) (A : ι → real_matrix g ℤ) : int_to_rat_matrix (∑ i ∈ s, A i) = ∑ i ∈ s, int_to_rat_matrix (A i) := by
  ext i j; simp [int_to_rat_matrix, Matrix.sum_apply]
theorem division_property_of_embedding {N : ℕ} {A B : real_matrix g ℤ} (h : approx_mod_integer N A B) : ∃ Z : real_matrix g ℤ, int_to_rat_matrix A - (N : ℚ) • int_to_rat_matrix Z = int_to_rat_matrix B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [int_to_rat_matrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem dual_cleared_by_denominator (φ : Module.Dual ℚ (real_matrix g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : fin_g_coproduct g × fin_g_coproduct g → ℤ,
    ∀ Z : real_matrix g ℤ, (F : ℚ) * φ (int_to_rat_matrix Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := common_denominator_exists_lie_ideal_classification_and_cocycle fun p : fin_g_coproduct g × fin_g_coproduct g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : int_to_rat_matrix Z = ∑ p : fin_g_coproduct g × fin_g_coproduct g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (int_to_rat_matrix Z)]
    simp [int_to_rat_matrix]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem of_target (matrix_divisibility_scaling_result : matrix_divisibility_scaling_matrix_quadratic_form_bounds) (PP : Set ((real_matrix g ℚ →ₗ[ℚ] real_matrix g ℚ) × Submodule ℚ (real_matrix g ℚ))) (a : ℕ → real_matrix g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : real_matrix g ℤ,
      (E : ℚ) • p.1 (int_to_rat_matrix (a N)) - (N : ℚ) • int_to_rat_matrix Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (int_to_rat_matrix B) ∈ p.2) ∧ approx_mod_integer N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (real_matrix g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : fin_g_coproduct g × fin_g_coproduct g → ℤ,
      (∀ Z : real_matrix g ℤ, (F : ℚ) * φ.1 (int_to_rat_matrix Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, morphism_evaluation_at_points⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := dual_cleared_by_denominator φ.1
    obtain ⟨F', hF', r', hr'⟩ := dual_cleared_by_denominator l
    have k : ∀ Z : real_matrix g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (int_to_rat_matrix Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, morphism_evaluation_at_points⟩ := morphism_evaluation_at_points N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ morphism_evaluation_at_points
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := matrix_divisibility_scaling_result (fin_g_coproduct g × fin_g_coproduct g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, residual_vector, point_y_coordinate⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => point_y_coordinate (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (real_matrix g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (real_matrix g ℚ))),
      φ (int_to_rat_matrix (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun residual_vector ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem symplectic_form_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem map_commutes_with_resultant {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : real_matrix g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, symplectic_form_map]; rfl
theorem anti_commutes_with_J_iff_rationalization {A : real_matrix g ℤ} : subring_second_projection_condition (int_to_rat_matrix A) ↔ subring_second_projection_condition A := by
  have := map_commutes_with_resultant (Int.castRingHom ℚ) A
  constructor
  · intro h; exact intEmbed_injective (this.trans (h.trans (by ext i j; simp [int_to_rat_matrix])))
  · intro h; unfold subring_second_projection_condition at h; rw [h, map_zero] at this; exact this.symm
theorem scaling_preserves_predicate_lie_ideal_classification_and_cocycle (N : ℕ) {A : real_matrix g ℤ} (h : subring_second_projection_condition A) : subring_second_projection_condition (decode_index N A) := by
  have := map_commutes_with_resultant (Int.castRingHom (ZMod N)) A
  unfold subring_second_projection_condition at h; rw [h, map_zero] at this; exact this.symm
theorem conjugation_level_set_image {R : Type} [CommRing R] {u v A : real_matrix g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : subring_second_projection_condition A) : subring_second_projection_condition (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold subring_second_projection_condition at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem approximation_preserves_predicate {ρ : ℂ ≃+* ℂ} {a b : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (m : is_Galois_equivariant_pair ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : real_matrix g ℤ} (h : approx_mod_integer N (u N * v) 1) (hA : subring_second_projection_condition A) : subring_second_projection_condition (decode_index N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := equiv_mod_iff_map_eq.1 c
  have e' := equiv_mod_iff_map_eq.1 h
  have j : decode_index N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := symplectic_form_map _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact conjugation_level_set_image e' e (scaling_preserves_predicate_lie_ideal_classification_and_cocycle N hA)
theorem double_J_conjugate_satisfies_predicate {R : Type} [CommRing R] (W : real_matrix g R) : subring_second_projection_condition (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold subring_second_projection_condition
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem J_conjugate_eq_self_under_predicate {R : Type} [CommRing R] {W : real_matrix g R} (h : subring_second_projection_condition W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def single_element (Y : real_matrix g ℚ) : real_matrix g ℚ →ₗ[ℚ] real_matrix g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def symplectic_adjoint_linear_map (g : ℕ) : real_matrix g ℚ →ₗ[ℚ] real_matrix g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem commutator_map_eval (Y A : real_matrix g ℚ) : single_element Y A = A * Y - Y * A := rfl
theorem symplectic_adjoint_map_eval (A : real_matrix g ℚ) : symplectic_adjoint_linear_map g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem symplectic_adjoint_approximation {N : ℕ} {A : real_matrix g ℤ} (h : subring_second_projection_condition (decode_index N A)) :
    ∃ Z : real_matrix g ℤ, ((1 : ℕ) : ℚ) • symplectic_adjoint_linear_map g (int_to_rat_matrix A) - (N : ℚ) • int_to_rat_matrix Z ∈ (⊥ : Submodule ℚ (real_matrix g ℚ)) := by
  have : approx_mod_integer N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    equiv_mod_iff_map_eq.2 ((map_commutes_with_resultant (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, morphism_evaluation_at_points⟩ := division_property_of_embedding this
  have e : int_to_rat_matrix (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = symplectic_adjoint_linear_map g (int_to_rat_matrix A) := map_commutes_with_resultant (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, morphism_evaluation_at_points, Submodule.mem_bot]
  ext i j; simp [int_to_rat_matrix]

end poly_q
end matrix_quadratic_form_bounds
