import Proofs.diophantine_axiom_framework
import Proofs.integral_closure_valuation_2
set_option autoImplicit false

open MvPolynomial NumberField derivation_frame_existence

namespace ideal_saturation_main_theorems
namespace complex_direction_in_slice
open derivation_frame_existence.completion_lipschitz_norm_bounds

theorem coeff_lift_surjective {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : column_degree_d_exponent_finset s N d → A) : map f (reconstruct_from_coefficients_ideal_saturation_main_theorems x) = reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => f (x α) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)

attribute [local irreducible] column_degree_d_exponent_finset reconstruct_from_coefficients_ideal_saturation_main_theorems matrix_substitution_polynomial

theorem equiv_fin_to_finsupp {L : Type} [Field L] {A B : ℝ} {t : L} (l : A ≤ B) (s : size_bound_class A t) : size_bound_class B t :=
  ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩

theorem sqrt_2 (pointwise_subset_of_family_eq : polynomial_action_properties) {s N n d a b : ℕ} {θ : V_sum N (index_data_structure s N d)} (𝒞 : combinatorial_data_structure s N n d a b θ) {K : Type} [Field K] [CharZero K]
    (x : column_degree_d_exponent_finset s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (alg_closed_val_extension_root : ¬ 𝒞.P K (reconstruct_from_coefficients_ideal_saturation_main_theorems x)) :
    ∃ u : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : column_degree_d_exponent_finset s N d → F),
      (∀ P : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ 𝒞.P F (reconstruct_from_coefficients_ideal_saturation_main_theorems y) := by
  let f : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →+* K := (aeval x : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := 𝒞.build_monic_poly (MvPolynomial (column_degree_d_exponent_finset s N d) ℚ ⧸ RingHom.ker f) K (reconstruct_from_coefficients_ideal_saturation_main_theorems fun α => Ideal.Quotient.mk _ (X α))
    ((pointwise_subset_of_family_eq s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ mv_poly_zero_coeff y h ne p => alg_closed_val_extension_root ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne mv_poly_zero_coeff (by
    rw [coeff_lift_surjective]
    exact (congrArg (fun t => 𝒞.P F (reconstruct_from_coefficients_ideal_saturation_main_theorems t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [coeff_lift_surjective] at r
  exact (congrArg (fun t => 𝒞.P K (reconstruct_from_coefficients_ideal_saturation_main_theorems t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem elim (pointwise_subset_of_family_eq : polynomial_action_properties) (e_anticommutation : nullstellensatz_certificates_exist) (s N c d : ℕ) : ∃ (q : ℕ) (ψ : Fin q → MvPolynomial (column_degree_d_exponent_finset s N d) ℚ),
    ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : column_degree_d_exponent_finset s N d → F),
      (ramification_condition_ramification_uniformization c d O (reconstruct_from_coefficients_ideal_saturation_main_theorems y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := e_anticommutation s N c d
  refine ⟨e.t, fun l => coefficient_extraction_ring_hom (reconstruct_from_coefficients_ideal_saturation_main_theorems (X : column_degree_d_exponent_finset s N d → MvPolynomial (column_degree_d_exponent_finset s N d) ℚ)) (e.φ l), fun F _ _ O y => ?_⟩
  obtain ⟨m1, rho_inv_mul_eq_one⟩ := (pointwise_subset_of_family_eq s N F 0).2.2.2.2.1 d y
  have c1 : (∀ α, (reconstruct_from_coefficients_ideal_saturation_main_theorems y).coeff α ∈ O) ↔ ∀ i, y i ∈ O := by
    refine ⟨fun h α => ?_, fun h β => ?_⟩
    · rw [← rho_inv_mul_eq_one α]
      exact h _
    · by_cases m : β ∈ column_degree_d_exponent_finset s N d
      · have e := rho_inv_mul_eq_one ⟨β, m⟩
        rw [show (reconstruct_from_coefficients_ideal_saturation_main_theorems y).coeff β = y ⟨β, m⟩ from e]
        exact h _
      · rw [notMem_support_iff.1 fun z => m (m1 z)]
        exact O.zero_mem
  have ev : ∀ l, coefficient_extraction_ring_hom (reconstruct_from_coefficients_ideal_saturation_main_theorems y) (e.φ l) = aeval y (coefficient_extraction_ring_hom (reconstruct_from_coefficients_ideal_saturation_main_theorems (X : column_degree_d_exponent_finset s N d → MvPolynomial (column_degree_d_exponent_finset s N d) ℚ)) (e.φ l)) := fun l => by
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →+* F, ∀ P, aeval y P = f P :=
      ⟨(aeval y : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ →ₐ[ℚ] F).toRingHom, fun _ => rfl⟩
    have h := ((pointwise_subset_of_family_eq s N _ (reconstruct_from_coefficients_ideal_saturation_main_theorems (X : column_degree_d_exponent_finset s N d → MvPolynomial (column_degree_d_exponent_finset s N d) ℚ))).2.2.2.2.2.1 F f).2.2.2.1 (e.φ l)
    have e' : (fun α => f (X α)) = y := funext fun α => (hf _).symm.trans (aeval_X y α)
    rw [coeff_lift_surjective, e'] at h
    rw [h, hf]
  rw [e.good F O (reconstruct_from_coefficients_ideal_saturation_main_theorems y) m1, c1]
  exact and_congr_right fun _ => exists_congr fun l => by rw [ev]

end complex_direction_in_slice
open complex_direction_in_slice derivation_frame_existence.completion_lipschitz_norm_bounds

theorem implies_main_result_derivation_frame_existence_2 : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist → main_frame_existence_theorem → derivation_frame_existence.height_bound_algebraic_independent_specialization_derivation_frame_existence_3 → derivation_frame_existence.height_bound_properties_derivation_frame_existence → bivariate_eval_subalgebra → uniform_boundedness_principle → main_structure_unitary_approximation_setup := by
  intro index_degree e_anticommutation fb paired_weight_bracket_h_e_op_o sh sp st s N n d a b c₀ θ 𝒞 membership_predicate_from_set_family r
  have pointwise_subset_of_family_eq := index_degree.matrix_substitution_polynomial
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, gt_implies_trivial_gt⟩ := elim pointwise_subset_of_family_eq e_anticommutation s N (N - (n + 1)) d
  have commute_with_ring_hom : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => valuation_one_iff_unit.2 ⟨h, trivial, trivial⟩
  obtain ⟨c, hc⟩ := st (column_degree_d_exponent_finset s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → 𝒞.P F (reconstruct_from_coefficients_ideal_saturation_main_theorems y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → ramification_condition_ramification_uniformization (N - (n + 1)) d O (reconstruct_from_coefficients_ideal_saturation_main_theorems y)) → bounded_coefficients_after_extension c M (reconstruct_from_coefficients_ideal_saturation_main_theorems y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨L, _, _, _, γ, l, z⟩ := h hr M M0 p go
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => equiv_fin_to_finsupp (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (z α)⟩) (by
    intro K _ _ x top
    by_cases one_point_to_k : 𝒞.P K (reconstruct_from_coefficients_ideal_saturation_main_theorems x)
    swap
    · obtain ⟨u, u0, h⟩ := sqrt_2 pointwise_subset_of_family_eq 𝒞 x top one_point_to_k
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    by_cases z : ∃ l, aeval x (ψ l) ≠ 0
    swap
    · refine ⟨1, 0, by simp, fun F _ _ y h _ _ M M0 _ go => ?_⟩
      obtain ⟨l, u⟩ := ((gt_implies_trivial_gt F ⊤ y).1 (go ⊤ (commute_with_ring_hom (Nat.cast_ne_zero.2 M0.ne')))).2
      exact (z ⟨l, mt (h _) (valuation_one_iff_unit.1 u).1⟩).elim
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, valuation_one_iff_unit]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, mem_2 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, f, g, ind, pair_zero_eq_eq, al, fr⟩ := fb s N n d a b c₀ θ 𝒞 membership_predicate_from_set_family ℚ K (reconstruct_from_coefficients_ideal_saturation_main_theorems x) _ one_point_to_k ((Set.toFinite _).image _) fun T u O o v => ⟨reconstruct_from_coefficients_ideal_saturation_main_theorems x, 1,
      (gt_implies_trivial_gt K O x).2 ((tt O o).1 ⟨T, u, v⟩), (pointwise_subset_of_family_eq s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw, h1⟩ := paired_weight_bracket_h_e_op_o K _ q p m x ψ τ f top z ind pair_zero_eq_eq fun O o => by
      simpa only [tt O o] using fr O o
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := sp s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨a', h1⟩ := h1 r
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, h_ceil_bound_5, h3⟩ := le_of_le_default a' one_pos b'
    refine ⟨u * u₀, c, by rw [map_mul]; exact mul_ne_zero u1 u0, fun F _ _ y h ne hr M M0 _ go => ?_⟩
    obtain ⟨H, H1, l1, sum_type_cardinality_bound⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y H hr H1 h ne fun j => equiv_fin_to_finsupp (l1 _ (h1 F y M hr M0 h
      (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (gt_implies_trivial_gt F O y).1 (go O v)) j)) (sh F _).1
    exact ⟨L, _, ‹_›, _, g', rk.trans h_ceil_bound_5, fun α => equiv_fin_to_finsupp sum_type_cardinality_bound (z' α)⟩)
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : column_degree_d_exponent_finset s N d → K, reconstruct_from_coefficients_ideal_saturation_main_theorems y = F := ⟨_, ((pointwise_subset_of_family_eq s N K F).2.2.2.1 d (𝒞.basic K F p).1).2.2.2⟩
  exact hc K y hr M M0 p go
end ideal_saturation_main_theorems
