import Proofs.gauge_data_framework
import Proofs.evaluation_matrix_nondegeneracy
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B ideal_saturation_main_theorems.E.bounded_degree_and_evaluation_matrix
open ideal_saturation_main_theorems.E.linear_forms_and_integrality_conditions (sign_of_bool map_commutes_with_multivariate_construction zmod_matrix_is_integer_lift)
open Fintype (card)
namespace ideal_saturation_main_theorems.C
theorem exists_bounded_monic_defining_polynomial.map_subst_x {N c : ℕ} {A B J : Type} [CommRing A] [CommRing B] [Fintype J] (ψ : A →+* B) (G : J → exponential_map_posdef N A) :
    (∀ q : _ → exponential_map_posdef N A, map ψ (∑ j, q j * sign_of_bool c G j) = ∑ j, map ψ (q j) * sign_of_bool c (span_2 ψ G) j) ∧ (∀ l (e : ℕ), map ψ (X l ^ e : exponential_map_posdef N A) = X l ^ e) ∧ ∀ n e, growack_properties_imply_nullstellensatz_bound (sign_of_bool c (span_2 ψ G)) n e = (growack_properties_imply_nullstellensatz_bound (sign_of_bool c G) n e).map ψ := by
  have e : ∀ j, sign_of_bool c (span_2 ψ G) j = map ψ (sign_of_bool c G j) := fun j => (map_commutes_with_multivariate_construction ψ G j).symm
  exact ⟨fun q => by simp only [map_sum, map_mul, e], fun l e => by rw [map_pow, map_X], fun n k => Matrix.ext fun α p => by
    simp only [Matrix.map_apply, growack_properties_imply_nullstellensatz_bound, Matrix.of_apply, ← coeff_map, map_mul, map_monomial, map_one, e]⟩
theorem exists_bounded_monic_defining_polynomial.hom (o : structure_gauge_data) {N c d q : ℕ} {A : Type} [CommRing A] {G : Fin q → exponential_map_posdef N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : (sign_of_bool c G j).IsHomogeneous (index_encoding c d j) := by
  obtain j | j := j
  · rw [sign_of_bool, index_encoding, Sum.elim_inl, Sum.elim_inl]
    exact h j
  · rw [sign_of_bool, index_encoding, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c h _ _
theorem exists_bounded_monic_defining_polynomial.rank_in_subset (o : structure_gauge_data) {N c : ℕ} {A J : Type} [CommRing A] [Fintype J] {G : J → exponential_map_posdef N A} : frobenius_energy_measure c G ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, ¬ is_pull_family (gen (sign_of_bool c G)) φ x := by
  refine forall₄_congr fun k _ φ x => ?_
  rw [((o.gen N A _ _).1 k φ x).1, ((o.gen N A _ _).1 k φ x).1, Sum.forall, Prod.forall, ← and_assoc, not_and]
  simp only [sign_of_bool, Sum.elim_inl, Sum.elim_inr, not_forall, ne_eq]
theorem exists_bounded_monic_defining_polynomial.one_2 (o : structure_gauge_data) (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → exponential_map_posdef N K) :
    (∀ Z, valuation_membership_condition_effective_nullstellensatz_framework Z c e G → valuation_membership_condition_effective_nullstellensatz_framework (φ '' Z) c e (span_2 φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O → valuation_membership_condition_effective_nullstellensatz_framework Z c e (span_2 φ G) → exists_lift_with_bounded_coeff c O G := by
  have i : ∀ {Z} {f : exponential_map_posdef N K}, closure_under_ops_analytic_closure_operations Z e f → closure_under_ops_analytic_closure_operations (φ '' Z) e (map φ f) := fun {_ f} a =>
    ⟨(Finset.sup_mono (support_map_subset φ f)).trans a.1, fun α => ⟨_, a.2 α, (coeff_map φ f α).symm⟩⟩
  refine ⟨fun Z h => ⟨fun j => i (h.1 j), fun l => (h.2 l).elim fun q a => ⟨fun j => map φ (q j), fun j => i (a.1 j), ?_⟩⟩, fun O Z pointwise_subset_of_family_eq h => ?_⟩
  · exact ((map_subst_x (c := c) φ G).2.1 l e).symm.trans ((congrArg (map φ) a.2).trans ((map_subst_x φ G).1 q))
  let ψ : O →+* L := φ.comp O.subtype
  replace pointwise_subset_of_family_eq : Z ⊆ Set.range ψ := fun x a => (pointwise_subset_of_family_eq a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  choose G₀ e0 using fun j => zmod_matrix_is_integer_lift ψ fun α => pointwise_subset_of_family_eq ((h.1 j).2 α)
  refine ⟨G₀, funext fun j => map_injective φ φ.injective ((map_map O.subtype φ (G₀ j)).trans (e0 j)), (rank_in_subset o).2 fun k _ χ x on => ?_⟩
  obtain ⟨l, xl⟩ := Function.ne_iff.1 on.1
  rw [← show span_2 ψ G₀ = span_2 φ G from funext e0] at h
  obtain ⟨q, a, b⟩ := h.2 l
  choose q₀ eq using fun j => zmod_matrix_is_integer_lift ψ fun α => pointwise_subset_of_family_eq ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  have u : X l ^ e = ∑ j, q₀ j * sign_of_bool c G₀ j := map_injective ψ (φ.injective.comp O.subtype_injective)
    (((map_subst_x (c := c) ψ G₀).2.1 l e).trans (b.trans ((map_subst_x ψ G₀).1 q₀).symm))
  have := on.2 _ (u.symm ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)) : X l ^ e ∈ gen (sign_of_bool c G₀))
  rw [eval₂_pow, eval₂_X] at this
  exact pow_ne_zero e xl this
open exists_bounded_monic_defining_polynomial in
theorem structure_gauge_data_implies_ideal_generation_covering : structure_gauge_data → ideal_generation_and_covering := by
  refine fun o => ⟨one_2 o, ?_⟩
  obtain ⟨f, hf, fin2_to_int_embedding⟩ := o.homogeneous_implication
  obtain ⟨g, hg, d_tau_bound_inequality⟩ := o.matrix_inverse_bound_2
  obtain ⟨C₀, hC, k⟩ := morphism_composition_predicate_morphism_family_closure o.closure_under_arithmetic_2 hf hg
  refine ⟨C₀, hC, fun σ N c d q M K _ _ G sz M0 hG go => ?_⟩
  obtain ⟨e, u, p, m, he, -, hp, hm, hc⟩ := k σ
  generalize C₀ σ = C' at hc ⊢
  have height_one_spectrum_at_five : ∀ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), index_encoding c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul (by omega : c ≤ σ) (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have colon_bound_2 : ∀ x ≤ e, card (monomial_map_structure N x) ≤ p := fun x a => (main_result_3_2 _ fun α h => antidiag_component_le_degree ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have period_matrix_col1 : card (monomial_map_structure N e) + card (Σ j : Fin q ⊕ (Fin c → Fin q) × (Fin c → Fin N), monomial_map_structure N (e - index_encoding c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((colon_bound_2 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => colon_bound_2 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add (by omega) (Nat.mul_le_mul (v6 _ (by omega) _ (by omega)) (v6 _ (by omega) _ (by omega)))
  obtain ⟨H, hH⟩ := Finite.exists_le fun a : _ × _ => Real.exp (Height.logHeight₁ (growack_properties_imply_nullstellensatz_bound (sign_of_bool c G) (fun j => e - index_encoding c d j) e a.1 a.2))
  obtain ⟨B, e2, r2⟩ := d_tau_bound_inequality m _ _ K (growack_properties_imply_nullstellensatz_bound (sign_of_bool c G) (fun j => e - index_encoding c d j) e) M (max 1 H) period_matrix_col1 M0 (le_max_left _ _)
    (fun i j => iterated_tower_bounds.mono (o.height_bound_14 K _).1 ((hH (i, j)).trans (le_max_right _ _))) fun O h => by
    obtain ⟨G₀, rfl, rk⟩ := go O h
    rw [(map_subst_x _ G₀).2.2]
    refine sqrt_2 O _ ?_
    rw [← (map_subst_x _ G₀).2.2]
    have hm := hom (c := c) o (G := span_2 (IsLocalRing.residue O) G₀) fun j => (IsHomogeneous.of_map (φ := G₀ j) O.subtype_injective (hG j)).map _
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    exact transition_matrix_injective _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (fin2_to_int_embedding _ N (by omega) _ _ _ _ (fun j => ⟨hm j, height_one_spectrum_at_five j⟩) ((exists_bounded_monic_defining_polynomial.rank_in_subset o).1 rk) e (by omega) _
      (isHomogeneous_monomial _ (equiv_fin_to_finsupp.1 α.2))) e (isHomogeneous_monomial _ (equiv_fin_to_finsupp.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := finite_set_enumerable (c := C') (Sum.elim (fun a : Fin q × monomial_map_structure N d => (G a.1).coeff a.2.1) (Function.uncurry B)) (by
      have x1 := Nat.mul_le_mul (by omega : q ≤ m) ((colon_bound_2 d (by omega)).trans (by omega : p ≤ m))
      have C0prime_lower_bound := Nat.mul_le_mul (le_add_self.trans period_matrix_col1) (le_self_add.trans period_matrix_col1)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin q]
      omega)
  refine ⟨e, by omega, y, ⟨fun j => ⟨(hG j).totalDegree_le.trans (by omega), fun α => or_iff_not_imp_left.2 fun n =>
    parameter_y_at_least_one (.inl (j, ⟨α, equiv_fin_to_finsupp.2 (by_contra fun z => n ((hG j).coeff_eq_zero z))⟩))⟩, fun l => ⟨_, fun j => ⟨(quadratic_limit_function _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (coeff_of_monomial_sum_in_range _ γ).imp_right fun ⟨β, q⟩ => q ▸ parameter_y_at_least_one (.inr (⟨j, β⟩, _))⟩, X_pow_eq_monomial.trans (lift_matrix_equation _ _ (fun j => ⟨hom o hG j,
        Nat.sub_add_cancel ((height_one_spectrum_at_five j).trans (by omega))⟩) e2 ⟨.single l e, equiv_fin_to_finsupp.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun O h i => ?_⟩
  obtain z | ⟨a | a, z⟩ := y2 i
  · exact z ▸ O.zero_mem
  · obtain ⟨G₀, rfl, -⟩ := go O h
    exact Set.mem_of_eq_of_mem (z.symm.trans (coeff_map O.subtype (G₀ a.1) _)) ((G₀ a.1).coeff a.2.1).2
  · exact Set.mem_of_eq_of_mem z.symm ((r2 _ _).2 O h)
end ideal_saturation_main_theorems.C
