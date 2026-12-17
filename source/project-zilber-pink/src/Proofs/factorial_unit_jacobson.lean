import Proofs.pade_approx_presentation
import Proofs.matrix_weight_support
import Proofs.adic_completeness_fixed_point
import Proofs.bruhat_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G approx_condition_A unit_separated_ring)
variable {n l p c : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B] {g g' : sq_matrix n A}

theorem factorial_unit_in_local_ring (hp : p.Prime) (h : c < p) (j : (p : A) ∈ (⊥ : Ideal A).jacobson) : IsUnit (c.factorial : A) := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : A) c.factorial :=
    Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt h)
  have := Ideal.mem_jacobson_bot.1 j (-u)
  rw [show (p : A) * -u + 1 = v * c.factorial by linear_combination -e] at this
  exact isUnit_of_mul_isUnit_right this
theorem factorial_le_tower_exp {c' : ℕ} (h : c' ≤ c) (u : IsUnit (c.factorial : A)) : IsUnit (c'.factorial : A) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem factorial_isUnit_map (u : IsUnit (c.factorial : A)) (f : A →+* B) : IsUnit (c.factorial : B) := map_natCast f _ ▸ u.map f
theorem integral_at_top (u : IsUnit (c.factorial : A)) : algebraic_group_decomposition.base_change_data c (⊤ : Subring A) := let ⟨b, e⟩ := u.exists_left_inv; ⟨b, trivial, e⟩
theorem twisted_discriminant (P : p_adic_complete_regular p A) : (p : A) ∈ (⊥ : Ideal A).jacobson :=
  haveI := P.2; IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem weight_condition_top_lattice_iff_field_extension : weight_condition_and_lattice_diff H ⊤ g ↔ is_good_transform H.L g := ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩
theorem invertibility_preserved_under_map (a : is_good_transform H.L g) (f : A →+* B) : is_good_transform H.L (g.map f) := (map_weight_support_and_adic_conditions_3 (weight_condition_top_lattice_iff_field_extension.2 a) f).1
theorem centralizer_iff_commutes_with_diagonals {S} : g ∈ approx_condition_A H A S ↔ multiplicative_submultiplicative H S g := forall₂_congr fun _ _ => not_imp_comm
theorem membership_characterization_root_group_frobenius {v} : v ∈ algebraic_group_decomposition.weight_ker_subgroup ⊤ μ ↔ v ⬝ᵥ μ = 0 := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem inverse_in_group (γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A) (h : g ∈ G H Λ ⊤) : g⁻¹ ∈ G H Λ ⊤ :=
  let ⟨_, a, e, _⟩ := γ.G_has_inverses h; inv_eq_right_inv e ▸ a
theorem group_G_member_satisfies_weight_condition_and_lattice_diff (γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A) (h : g ∈ G H Λ ⊤) : weight_condition_and_lattice_diff H Λ g := ⟨γ.G_is_in_domain h, centralizer_iff_commutes_with_diagonals.1 (γ.group_G_le_weight_submonoid h).2⟩

structure minimal_idempotent_structure (H : graded_structure n l) (c : ℕ) : Prop where
  parameterized_level_map : ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → unit_separated_ring H R ∧ algebraic_group_decomposition.differential_order.graded_hopf_algebra_structure H R
  loc : ∀ (R : Type) [CommRing R] [IsLocalRing R], IsUnit (c.factorial : R) → ∀ g : sq_matrix n R, is_good_transform H.L g →
    ∀ (F : Type) [Field F] (f : R →+* F), g.map f ∈ G H ⊤ (⊤ : Subring F) → g ∈ G H ⊤ (⊤ : Subring R)
theorem conditional_select (h : algebraic_group_decomposition.structural_axioms) (σ : algebraic_group_decomposition.Std H) : ∃ c, 0 < c ∧ minimal_idempotent_structure H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, parameterized_level_map⟩ := σ.parameterized_level_map
  refine ⟨c + c', by omega, parameterized_level_map _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (parameterized_level_map _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := factorial_le_tower_exp (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (integral_at_top v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (integral_at_top v) 1).1 (one_weight_support_and_adic_conditions (Λ := ⊤)).1
  rw [algebraic_group_decomposition.K_equals_G_when_two_is_unit γ.two] at hk hk₁
  have t : ∀ {δ : sq_matrix n ℤ} {g k : sq_matrix n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (integral_at_top (factorial_isUnit_map v f)) _).1 (invertibility_preserved_under_map a f)).unique
    ⟨d, _, algebraic_group_decomposition.K_equals_G_when_two_is_unit (γ.map f).two ▸ algebraic_group_decomposition.map_matrix_preserves_group f γ.two hk, t e⟩
    ⟨d₁, _, algebraic_group_decomposition.K_equals_G_when_two_is_unit (γ.map f).two ▸ mul_mem (algebraic_group_decomposition.map_matrix_preserves_group f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.tohypothesis_structure_nonzero_weights.G_has_inverses hk₁
  have : g = k' * k := regular_scalar_cancellation v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem minimal_idempotent_structure.mono (κ : minimal_idempotent_structure H c) {c' : ℕ} (h : c ≤ c') : minimal_idempotent_structure H c' :=
  ⟨fun R _ u => κ.parameterized_level_map R (factorial_le_tower_exp h u), fun R _ _ u => κ.loc R (factorial_le_tower_exp h u)⟩
theorem tag_of [IsLocalRing A] (γ : unit_separated_ring H A) (δ : algebraic_group_decomposition.differential_order.graded_hopf_algebra_structure H A) (h : g ∈ G H ⊤ ⊤) (a : weight_condition_and_lattice_diff H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) g) :
    g ∈ G H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) ⊤ := by
  have s := centralizer_iff_commutes_with_diagonals.2 a.2
  obtain ⟨u, hu, u', hu', m, hm, e⟩ := γ.at_2 δ h (algebraic_group_decomposition.lead_unit_from_inverse_and_weight (ν := μ) (mul_nonsing_inv _ (bounded_det_F a))
    (.inr (algebraic_group_decomposition.nonneg_stabilizer_decomposition (algebraic_group_decomposition.weight_support_monotone s fun v z => (membership_characterization_root_group_frobenius.1 z).ge)).2))
  obtain ⟨v, boolean_component_weight, -, e'⟩ := γ.tohypothesis_structure_nonzero_weights.U_has_inverses hu
  have submatrix_2 := (γ.tohypothesis_structure_nonzero_weights.group_G_le_weight_submonoid hm).2
  have : g - m = m * (u' - 1) - (v - 1) * g := by
    rw [sub_mul, e, ← mul_assoc, ← mul_assoc, e']; noncomm_ring
  rw [sub_eq_zero.1 (algebraic_group_decomposition.projection_zero_index (S' := {w | w ⬝ᵥ μ ≠ 0}) (sub_mem s submatrix_2) (this ▸ sub_mem
    (algebraic_group_decomposition.weight_support_mul submatrix_2 (γ.tohypothesis_structure_nonzero_weights.up_positive_definite_criterion.1 hu').2 fun x a y b => ?_) (algebraic_group_decomposition.weight_support_mul (γ.tohypothesis_structure_nonzero_weights.up_positive_definite_criterion.1 boolean_component_weight).2 s fun x a y b => ?_))
    fun v a b => b (membership_characterization_root_group_frobenius.1 a))]
  · exact hm
  · have := membership_characterization_root_group_frobenius.1 a; have := b.2; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
  · have := membership_characterization_root_group_frobenius.1 b; have := a.2; rw [dotProduct_neg] at this; simp only [Set.mem_setOf_eq, add_dotProduct]; omega
theorem minimal_idempotent_structure.affine_set [IsDomain A] (κ : minimal_idempotent_structure H c) (u : IsUnit (c.factorial : A)) (a : is_good_transform H.L g) {F : Type} [Field F] (f : A →+* F) :
    g.map f ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A (FractionRing A)) ∈ G H ⊤ ⊤ := by
  haveI := RingHom.ker_isPrime f
  let R := Localization.AtPrime (RingHom.ker f)
  have v := factorial_isUnit_map u (algebraMap A R)
  have t : ∀ (K : Type) [Field K] (s : A →+* K), (∀ y : (RingHom.ker f).primeCompl, IsUnit (s y)) →
      (g.map s ∈ G H ⊤ ⊤ ↔ g.map (algebraMap A R) ∈ G H ⊤ ⊤) := fun K _ s hs => by
    have e : (g.map (algebraMap A R)).map (IsLocalization.lift hs) = g.map s := Matrix.ext fun i j => IsLocalization.lift_eq hs _
    exact e ▸ ⟨κ.loc R v _ (invertibility_preserved_under_map a _) K _, algebraic_group_decomposition.map_matrix_preserves_group _ (κ.parameterized_level_map R v).1.two⟩
  exact (t F f fun y => Ne.isUnit y.2).trans (t _ _ fun y => Ne.isUnit fun z => y.2 (by
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective A _) _ z]; exact zero_mem _)).symm
theorem minimal_idempotent_structure.p_prime_in_ring (κ : minimal_idempotent_structure H c) (u : IsUnit (c.factorial : A)) (a : is_good_transform H.L g) {Q : Ideal A} (q : Q.IsPrime) {F F' : Type} [Field F]
    [Field F'] {f : A →+* F} {f' : A →+* F'} (e : ∀ x ∈ Q, f x = 0) (e' : ∀ x ∈ Q, f' x = 0) (h : g.map f ∈ G H ⊤ ⊤) :
    g.map f' ∈ G H ⊤ ⊤ :=
  (κ.affine_set (factorial_isUnit_map u (Ideal.Quotient.mk Q)) (invertibility_preserved_under_map a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f' e')).2
    ((κ.affine_set (factorial_isUnit_map u (Ideal.Quotient.mk Q)) (invertibility_preserved_under_map a (Ideal.Quotient.mk Q)) (Ideal.Quotient.lift Q f e)).1 h)

theorem core_morphism_map (h : algebraic_group_decomposition.structural_axioms) : jacobson_radical_condition := fun _ _ _ σ => let ⟨c, c0, κ⟩ := conditional_select h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.affine_set (factorial_unit_in_local_ring hp hc j) a f').2 ((κ.affine_set (factorial_unit_in_local_ring hp hc j) a f).1 hf)⟩⟩

end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
