import Proofs.integer_matrix_mod_equivalence

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

theorem rational_matrix_denominator_bound {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem rep_mul_integrable (A : matrix_over g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : matrix_over g ℤ, omega_is_good B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := rational_matrix_denominator_bound fun p : fin_g_coproduct g × fin_g_coproduct g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem intEmbed_injective {A B : matrix_over g ℤ} (h : omega_is_good A = omega_is_good B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem int_to_rat_add (A B : matrix_over g ℤ) : omega_is_good (A + B) = omega_is_good A + omega_is_good B := by ext i j; simp [omega_is_good]
theorem int_to_rat_sub (A B : matrix_over g ℤ) : omega_is_good (A - B) = omega_is_good A - omega_is_good B := by ext i j; simp [omega_is_good]
theorem int_to_rat_smul (n : ℤ) (A : matrix_over g ℤ) : omega_is_good (n • A) = (n : ℚ) • omega_is_good A := by
  ext i j; simp only [omega_is_good, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem embedding_finite_sum {ι : Type} (s : Finset ι) (A : ι → matrix_over g ℤ) : omega_is_good (∑ i ∈ s, A i) = ∑ i ∈ s, omega_is_good (A i) := by
  ext i j; simp [omega_is_good, Matrix.sum_apply]
theorem division_property_of_embedding {N : ℕ} {A B : matrix_over g ℤ} (h : approx_mod_integer N A B) : ∃ Z : matrix_over g ℤ, omega_is_good A - (N : ℚ) • omega_is_good Z = omega_is_good B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [omega_is_good, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem dual_cleared_by_denominator (φ : Module.Dual ℚ (matrix_over g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : fin_g_coproduct g × fin_g_coproduct g → ℤ,
    ∀ Z : matrix_over g ℤ, (F : ℚ) * φ (omega_is_good Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := rational_matrix_denominator_bound fun p : fin_g_coproduct g × fin_g_coproduct g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : omega_is_good Z = ∑ p : fin_g_coproduct g × fin_g_coproduct g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (omega_is_good Z)]
    simp [omega_is_good]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem Z_satisfies_relation (matrix_divisibility_scaling_result : matrix_divisibility_scaling_matrix_quadratic_form_bounds) (PP : Set ((matrix_over g ℚ →ₗ[ℚ] matrix_over g ℚ) × Submodule ℚ (matrix_over g ℚ))) (a : ℕ → matrix_over g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : matrix_over g ℤ,
      (E : ℚ) • p.1 (omega_is_good (a N)) - (N : ℚ) • omega_is_good Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (omega_is_good B) ∈ p.2) ∧ approx_mod_integer N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (matrix_over g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : fin_g_coproduct g × fin_g_coproduct g → ℤ,
      (∀ Z : matrix_over g ℤ, (F : ℚ) * φ.1 (omega_is_good Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, one_point_weighted_sum_probabilistic_independence_bounds⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := dual_cleared_by_denominator φ.1
    obtain ⟨F', hF', r', hr'⟩ := dual_cleared_by_denominator l
    have k : ∀ Z : matrix_over g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (omega_is_good Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := one_point_weighted_sum_probabilistic_independence_bounds N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ one_point_weighted_sum_probabilistic_independence_bounds
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := matrix_divisibility_scaling_result (fin_g_coproduct g × fin_g_coproduct g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, y0_in_domain_X, point_y_coordinate⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => point_y_coordinate (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (matrix_over g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (matrix_over g ℚ))),
      φ (omega_is_good (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun y0_in_domain_X ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem symplectic_form_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem antisymmetric_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : matrix_over g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, symplectic_form_map]; rfl
theorem anti_commutes_with_J_iff_rationalization {A : matrix_over g ℤ} : anti_commutes_with_J (omega_is_good A) ↔ anti_commutes_with_J A := by
  have := antisymmetric_map (Int.castRingHom ℚ) A
  constructor
  · intro h; exact intEmbed_injective (this.trans (h.trans (by ext i j; simp [omega_is_good])))
  · intro h; unfold anti_commutes_with_J at h; rw [h, map_zero] at this; exact this.symm
theorem scaling_preserves_predicate_lie_ideal_classification_and_cocycle (N : ℕ) {A : matrix_over g ℤ} (h : anti_commutes_with_J A) : anti_commutes_with_J (gamma_existence_2 N A) := by
  have := antisymmetric_map (Int.castRingHom (ZMod N)) A
  unfold anti_commutes_with_J at h; rw [h, map_zero] at this; exact this.symm
theorem conjugation_preserves_predicate {R : Type} [CommRing R] {u v A : matrix_over g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : anti_commutes_with_J A) : anti_commutes_with_J (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold anti_commutes_with_J at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem approximation_preserves_predicate {ρ : ℂ ≃+* ℂ} {a b : triplet_structure g} {u : ℕ → matrix_over g ℤ} (m : is_Galois_equivariant_pair ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : matrix_over g ℤ} (h : approx_mod_integer N (u N * v) 1) (hA : anti_commutes_with_J A) : anti_commutes_with_J (gamma_existence_2 N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := equiv_mod_iff_map_eq.1 c
  have e' := equiv_mod_iff_map_eq.1 h
  have j : gamma_existence_2 N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := symplectic_form_map _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact conjugation_preserves_predicate e' e (scaling_preserves_predicate_lie_ideal_classification_and_cocycle N hA)
theorem double_J_conjugate_satisfies_predicate {R : Type} [CommRing R] (W : matrix_over g R) : anti_commutes_with_J (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold anti_commutes_with_J
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem J_conjugate_eq_self_under_predicate {R : Type} [CommRing R] {W : matrix_over g R} (h : anti_commutes_with_J W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def commutator_x (Y : matrix_over g ℚ) : matrix_over g ℚ →ₗ[ℚ] matrix_over g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def symplectic_adjoint_linear_map (g : ℕ) : matrix_over g ℚ →ₗ[ℚ] matrix_over g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem commutator_map_eval (Y A : matrix_over g ℚ) : commutator_x Y A = A * Y - Y * A := rfl
theorem symplectic_adjoint_map_eval (A : matrix_over g ℚ) : symplectic_adjoint_linear_map g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem symplectic_adjoint_approximation {N : ℕ} {A : matrix_over g ℤ} (h : anti_commutes_with_J (gamma_existence_2 N A)) :
    ∃ Z : matrix_over g ℤ, ((1 : ℕ) : ℚ) • symplectic_adjoint_linear_map g (omega_is_good A) - (N : ℚ) • omega_is_good Z ∈ (⊥ : Submodule ℚ (matrix_over g ℚ)) := by
  have : approx_mod_integer N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    equiv_mod_iff_map_eq.2 ((antisymmetric_map (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := division_property_of_embedding this
  have e : omega_is_good (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = symplectic_adjoint_linear_map g (omega_is_good A) := antisymmetric_map (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, one_point_weighted_sum_probabilistic_independence_bounds, Submodule.mem_bot]
  ext i j; simp [omega_is_good]

end poly_q
end matrix_quadratic_form_bounds
