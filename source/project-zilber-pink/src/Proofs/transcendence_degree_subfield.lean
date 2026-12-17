import Proofs.lie_slice_approximation
import Proofs.bounded_cover_prime_ideal
import Proofs.alg_closure_countability
import Proofs.algebraic_independence_adjoin
import Proofs.subfield_coeff_rescaling

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.transcendence_degree
open matrix_quadratic_form_bounds.F approximation_growth_bounds.graded_finite_generation approximation_growth_bounds.lie_ideal_chart_cover_axioms_bundle MvPolynomial IntermediateField
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

def has_transcendence_degree_transcendence_degree (D : ℕ) (K : Subfield ℂ) : Prop := ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ K) ∧
  field_data (adjoin ℚ (Set.range t)) D K
def positive_valuation_set (K : Subfield ℂ) : Subfield ℂ := (algebraicClosure K ℂ).toSubfield
def true_side_finset (K : Subfield ℂ) (ζ : ℂ) {w : ℕ} (s : Fin w → ℂ) : Subfield ℂ := Subfield.closure (K ∪ {ζ} ∪ Set.range s)

variable {D z w : ℕ} {K : Subfield ℂ} {ζ : ℂ}

theorem has_transcendence_degree_transcendence_degree.countable_coeff_polynomial_set (h : has_transcendence_degree_transcendence_degree D K) : Countable K := by
  obtain ⟨r, t, -, -, L, h1, -, h3⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (adjoin ℚ (Set.range t)) L).trans
    (max_le ((cardinalMk_adjoin_le _ _).trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact (Set.inclusion_injective h3).countable
theorem has_transcendence_degree_transcendence_degree.to_nat_primrec (h : has_transcendence_degree_transcendence_degree D K) : 0 < D := by
  obtain ⟨r, t, -, -, L, h1, h2, -⟩ := h
  exact Module.finrank_pos.trans_le h2
theorem subset_algebraic_closure_transcendence_degree : (K : Set ℂ) ⊆ positive_valuation_set K := fun x hx => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))
theorem le_adjoin_element_and_set (s : Fin w → ℂ) : K ≤ true_side_finset K ζ s := fun _ h => Subfield.subset_closure (.inl (.inl h))
theorem mem_adjoin_element_and_set (s : Fin w → ℂ) (i) : s i ∈ true_side_finset K ζ s := Subfield.subset_closure (.inr ⟨i, rfl⟩)
theorem adjoin_element_and_set_countable [Countable K] (s : Fin w → ℂ) : Countable (true_side_finset K ζ s) := by
  have : Countable ((K : Set ℂ) ∪ {ζ} ∪ Set.range s : Set ℂ) :=
    (((Set.countable_coe_iff.1 ‹_›).union (Set.countable_singleton _)).union (Set.countable_range s)).to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem alg_indep_equiv_over_closure {s : Fin w → ℂ} : AlgebraicIndependent (positive_valuation_set K) s ↔ AlgebraicIndependent K s :=
  ⟨fun h => AlgebraicIndependent.restrictScalars (algebraMap K (algebraicClosure K ℂ)).injective
    (show AlgebraicIndependent (algebraicClosure K ℂ) s from h), fun h => h.algebraicClosure⟩

theorem root_of_unity_transcendence (hz : 0 < z) (hζ : ζ ^ z = 1) (A : Type) [Field A] [Algebra A ℂ] (s : Fin w → ℂ)
    (h : ∀ L : IntermediateField A ℂ, (K : Set ℂ) ⊆ L ∧ ∀ i, s i ∈ L) : field_data A z (true_side_finset K ζ s) := by
  obtain ⟨L, h1, h2, h3⟩ := root_of_unity_bounded_cover (A := A) hz hζ
  refine ⟨L, h1, h2, (Subfield.closure_le (t := L.toSubfield)).2 (Set.union_subset (Set.union_subset (h L).1 h3) ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact (h L).2 i

theorem transcendence_degree_multiplicative {A : Type} [Field A] [Algebra A ℂ] {E : Subfield ℂ} {n d : ℕ} {B : Set ℂ} (h : field_data A n E) (h' : field_data E d B) :
    field_data A (n * d) B := h.trans fun _ hL => h'.over fun a => ⟨⟨a, hL a.2⟩, rfl⟩

theorem alg_indep_reduction_to_rational (hK : has_transcendence_degree_transcendence_degree D K) (hz : 0 < z) (hζ : ζ ^ z = 1) {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) :
    ∃ (r : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧ field_data (adjoin ℚ (Set.range b)) (D * z) (true_side_finset K ζ s) := by
  obtain ⟨r, t, ht, weighted_sum_bound_sieve_approximation_implications, hG⟩ := hK
  have hle : Algebra.adjoin ℚ (Set.range t) ≤ (K.toIntermediateField fun q => by simp).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact weighted_sum_bound_sieve_approximation_implications i)
  letI : Algebra (Algebra.adjoin ℚ (Set.range t)) K :=
    ((algebraMap (Algebra.adjoin ℚ (Set.range t)) ℂ).codRestrict K fun a => hle a.2).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range t)) K ℂ := .of_algebraMap_eq fun _ => rfl
  have hi := AlgebraicIndependent.sumElim_iff.2
    ⟨ht, AlgebraicIndependent.restrictScalars (K := K) (fun a b h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)) hs⟩
  refine ⟨_, Sum.elim s t ∘ finSumFinEquiv.symm, hi.comp _ (Equiv.injective _), ?_⟩
  rw [(Equiv.surjective _).range_comp, Set.Sum.elim_range]
  refine (hG.over fun a => ⟨⟨a, adjoin.mono _ _ _ Set.subset_union_right a.2⟩, rfl⟩).trans fun L hL =>
    root_of_unity_transcendence hz hζ L s fun L' => ⟨fun a ha => L'.algebraMap_mem ⟨a, hL ha⟩, fun i => L'.algebraMap_mem
      ⟨s i, L.algebraMap_mem ⟨s i, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩⟩⟩

section
variable {κ : Type}
theorem relation_transitive_transcendence_and_degree_bounds {a b y z : κ → ℂ} (hy : valid_params_probabilistic_independence_bounds a y) (hz : valid_params_probabilistic_independence_bounds b z) (hyz : valid_params_probabilistic_independence_bounds y z) : valid_params_probabilistic_independence_bounds a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  exact ⟨t⁻¹ * u * s, by simp [hs, ht, hu], by rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ ht]⟩
theorem property_respects_relation {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : bounded_field_degree E d x) (hp : valid_params_probabilistic_independence_bounds x y) : bounded_field_degree E d y := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact bounded_lattice_approximation.dependent_transfer (fun a b => mul_div_mul_left _ _ hs) h
end

variable (f : symplectic_structure) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {is_toric_image_set : Set A → Prop}
  {sp : A → Set A} {bound_predicate : Set A → ℕ → Prop} (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) (hS : Spec X θ is_toric_image_set sp bound_predicate ζ) (hz : 0 < z) (hζ : ζ ^ z = 1)
  (hK : has_transcendence_degree_transcendence_degree D K) {δ : ℕ} {V : Set A} (hV : definable_set_via_polynomials X θ K δ V)
include f hM

theorem dim_bound_for_special_set {W : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) : dim X (theta_specialization θ) W ≤ Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  rw [(f.dimension_equals_height A κ X θ 𝒯 hM).2 W c hW ⟨τ, hτ, hc⟩]
  exact (f.smoothness_lifted_2 κ _ (((f.clifford_identities A κ X θ 𝒯 hM).2 c).1 W hW ⟨τ, hτ, hc⟩).1).2.1

include hS hK hV
theorem exists_point_mapping_to_special_set {W : Set A} (hW : is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W) : ∃ p ∈ X, unit_avoidance_subset X θ (positive_valuation_set K) p = W := by
  have := hK.countable_coeff_polynomial_set
  have hac := algebraic_closure_is_alg_closed_algebraic_closure_countability_3 K
  have hN := f.height_bound_implies_2 A X (theta_specialization θ) (f.dimension_equals_height A κ X θ 𝒯 hM).1
  obtain ⟨p, hpW, h_covering_prop⟩ := (f.lie_adjoint_bilinear_forms A κ X θ 𝒯 hM).1 W (positive_valuation_set K) hW.1 (Set.countable_coe_iff.mp (algebraic_closure_countable_algebraic_closure_countability_3 K))
  have hpX : p ∈ X := (h_covering_prop hpW).1
  have hsub := ((f.lie_adjoint_bilinear_forms A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (positive_valuation_set K) hac p hpX).1
  have h_theta_2 := ((f.gaussian_sum_period_domain_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hS).2.1 (positive_valuation_set K) hac p hpX).2
  refine ⟨p, hpX, by_contra fun kernel_nonzero => ?_⟩
  have hlt : W ⊂ unit_avoidance_subset X θ (positive_valuation_set K) p := lt_of_le_of_ne h_covering_prop (Ne.symm kernel_nonzero)
  have h1 := hW.2.2 _ hsub hlt fun τ hτ => by
    obtain ⟨T, hT, mem_v⟩ := hV.root_map_closed_map subset_algebraic_closure_transcendence_degree
    have hp := hW.2.1 hpW
    rw [mem_v] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have h4 := (hN.2.2.2.2 W hW.1).2 _ hsub hlt
  rw [h_theta_2 W hpW h_covering_prop, h_theta_2 _ (h_covering_prop hpW) subset_rfl] at h1
  omega

variable {b n C d₀ : ℕ} (hb : 0 < b) (hX : ∀ d, ∀ p ∈ X, bounded_field_degree ⊥ d (θ p) → ∃ N ≤ b * d ^ b, bound_predicate (sp p) N)
  (hO : bounded_rank_condition_approximation_growth_bounds X θ sp bound_predicate (δ + 1) n C) (hd : ∀ d, d ^ n ≤ C ^ n * (b * (D * z * d) ^ b) → d ≤ d₀)
include hz hζ hb hX hO hd

theorem pointwise_algebraic_independence_and_height_bound {p : A} (hp : p ∈ X) (hW : is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V (unit_avoidance_subset X θ (positive_valuation_set K) p)) (hw : dim X (theta_specialization θ) (unit_avoidance_subset X θ (positive_valuation_set K) p) = w)
    {c₀ : κ} (hc : θ p c₀ ≠ 0) {j : Fin w → κ} {s : Fin w → ℂ} (hj : proportional_entries_from θ c₀ p ∘ j = s) (hs : AlgebraicIndependent K s) :
    p ∈ {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} ∧ ¬ level_relation X θ sp {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} p ∧
      bounded_field_degree (true_side_finset K ζ s) d₀ (θ p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, bound_predicate (sp p) N := by
  classical
  subst hw hj
  have := hK.countable_coeff_polynomial_set
  have hac := algebraic_closure_is_alg_closed_algebraic_closure_countability_3 K
  obtain ⟨r, t, ht, hG⟩ := alg_indep_reduction_to_rational hK hz hζ hs
  have h_pair_elim : ∀ d, ∀ q ∈ X, bounded_field_degree (true_side_finset K ζ (proportional_entries_from θ c₀ p ∘ j)) d (θ q) → ∃ N ≤ b * (D * z * d) ^ b, bound_predicate (sp q) N :=
    fun d q hq h_q_in_omega_set => bounded_lattice_approximation.bounded_specialization_main f.clifford_identities f.valuation_bounds_3 f.lie_adjoint_bilinear_forms hM hS (hX _) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨bound_iterated, k_leq_R_bound⟩ := (transcendence_degree_multiplicative (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).sum_coprincipal_collapse
      exact modular_form_submodule.spec f.nonzero_divisor_lifting ht x _ G bound_iterated k_leq_R_bound h2 h3) hq h_q_in_omega_set
  have hpV : p ∈ {τ ∈ V | ∀ i, θ τ (j i) = (proportional_entries_from θ c₀ p ∘ j) i * θ τ c₀} :=
    ⟨hW.2.1 ⟨hp, fun _ _ h => h⟩, fun i => (div_mul_cancel₀ _ hc).symm⟩
  have hnj := f.discriminant_bounds A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hS (positive_valuation_set K) (algebraic_closure_countable_algebraic_closure_countability_3 K) hac V (hV.root_map_closed_map subset_algebraic_closure_transcendence_degree) p hp hW c₀ j hc
    (alg_indep_equiv_over_closure.2 hs)
  have h_in_alg_closure : ∀ c, proportional_entries_from θ c₀ p c ∈ algebraicClosure (true_side_finset K ζ (proportional_entries_from θ c₀ p ∘ j)) ℂ := fun c => by
    refine dependent_element_in_algebraic_closure (K := positive_valuation_set K) _
      (fun k hk => algebraic_preserved_under_extension_algebraic_closure_countability_3 (le_adjoin_element_and_set _) (mem_algebraicClosure_iff.1 hk)) (mem_adjoin_element_and_set _) (alg_indep_equiv_over_closure.2 hs) _ fun hi => ?_
    have hle := ((((f.lie_adjoint_bilinear_forms A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (positive_valuation_set K) hac p hp).2 c₀ hc).2 _).2
      ⟨Fin.cons c j, by rw [Fin.comp_cons]; exact hi⟩
    omega
  obtain ⟨d, σ, d_sigma_property, sigma_threshold, hpd, h_alg_cond⟩ := (f.galois_irred_dim _ (adjoin_element_and_set_countable (proportional_entries_from θ c₀ p ∘ j))).2.2 κ (θ p) (hM.ne p hp) fun c₁ c => by
    rw [← bounded_lattice_approximation.ratio_invariant_under_shift hc]
    exact mem_algebraicClosure_iff.1 (div_mem (h_in_alg_closure c) (h_in_alg_closure c₁))
  have h_prim_root : ∀ i, σ i ζ = ζ := fun i => d_sigma_property i ζ (Subfield.subset_closure (.inl (.inr rfl)))
  choose q hq conj_property using fun i => hS.p_adic_main_theorem (σ i) (h_prim_root i) p hp
  have hqV := fun i => ((((f.gaussian_sum_period_domain_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hS).2.2 (σ i) (h_prim_root i)).2 p (q i) (hq i)).2 _ (d_sigma_property i)).2 _
    ((hV.lead_from_matrix _ (le_adjoin_element_and_set _) c₀ j _ (mem_adjoin_element_and_set _)).root_map_closed_map subset_rfl)
  have hinj : ∀ i i', valid_params_probabilistic_independence_bounds (θ (q i)) (θ (q i')) → i = i' := fun i i' h =>
    h_alg_cond i i' (relation_transitive_transcendence_and_degree_bounds (hq i).2.2 (hq i').2.2 h)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨L, a1, a2, a3⟩ := hpd
  have factorial_smul_divided_power : 0 < d := Module.finrank_pos.trans_le a2
  have hD := hK.to_nat_primrec
  have iterated_deriv_eq : d ≤ d₀ := hd d (by
    have := hO _ (hV.lead_from_matrix ⊤ (Set.subset_univ _) c₀ j (proportional_entries_from θ c₀ p ∘ j) fun _ => trivial) (dim X (theta_specialization θ) (sp p))
      (b * (D * z * d) ^ b) (Finset.univ.image q) (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun i _ =>
        ⟨(hqV i).1.1 hpV, conj_property i, h_pair_elim d _ (hq i).2.1 (property_respects_relation (sigma_threshold i) (hq i).2.2)⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg q (hinj i i' h))
      (Finset.forall_mem_image.2 fun i _ h => hnj ((hqV i).2 h))
    rwa [hcard] at this)
  exact ⟨hpV, hnj, ⟨L, a1, a2.trans iterated_deriv_eq, a3⟩, h_pair_elim d₀ p hp ⟨L, a1, a2.trans iterated_deriv_eq, a3⟩⟩

theorem auxiliary_polynomial_and_height_bound {W : Set A} (hW : is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W) (hw : dim X (theta_specialization θ) W = w) :
    (∀ c : Fin (w + 2) → κ, ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ complex_structure_matrix K ((Fintype.card κ + 1) * (z * d₀) + 1) P ∧
      ∀ τ ∈ W, eval (θ τ ∘ c) P = 0) ∧
    ∃ p ∈ X, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} (sp p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, bound_predicate (sp p) N := by
  have hle := dim_bound_for_special_set f hM hW.1
  obtain ⟨p, hp, rfl⟩ := exists_point_mapping_to_special_set f hM hS hK hV hW
  have hac := algebraic_closure_is_alg_closed_algebraic_closure_countability_3 K
  have scaled_transcendence_basis : ∀ c₀, θ p c₀ ≠ 0 → ∃ j : Fin w → κ, AlgebraicIndependent K (proportional_entries_from θ c₀ p ∘ j) := fun c₀ hc =>
    (((((f.lie_adjoint_bilinear_forms A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (positive_valuation_set K) hac p hp).2 c₀ hc).2 w).1 hw.ge).imp fun _ => alg_indep_equiv_over_closure.1
  refine ⟨fun c => ?_, p, hp, ⟨⟨(hS.least p hp).1.1, ((f.gaussian_sum_period_domain_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hS).2.1 (positive_valuation_set K) hac p hp).1⟩,
    fun S h => (hS.least p hp).2 ⟨h.1, h.2 ⟨hp, fun _ _ h => h⟩⟩⟩, ?_⟩
  · have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) K), P ≠ 0 ∧ k ≤ (Fintype.card κ + 1) * (z * d₀) + 1 ∧
        P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap K ℂ) (rename c P)) = 0 := by
      by_cases hc : θ p (c 0) = 0
      · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
      obtain ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := algebraic_dependence_from_bounded_cover (A := K) (n := z * d₀) (proportional_entries_from θ (c 0) p) (scaled_transcendence_basis _ hc) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := (pointwise_algebraic_independence_and_height_bound f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.1
        exact transcendence_degree_multiplicative (root_of_unity_transcendence hz hζ _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap K _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
        (c ∘ Fin.succ)
      obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := ultrapower_hom_exists R r1
      refine ⟨_, P, p1, (r2.trans (Nat.mul_le_mul_right _ (by omega))).trans (Nat.le_succ _), p2, ?_⟩
      rw [← bounded_lattice_approximation.eval_vanishing_invariant_under_shift (p2.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← minimum_exponential_sum_implies_zero_derivative, ← two_pow_le_ack_three]
      congr 2
      funext i
      exact Fin.cases (div_self hc) (fun _ => rfl) i
    obtain ⟨k, P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := this
    refine ⟨map (algebraMap K ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 p1,
      ⟨⟨k, p2, two_pow_le_ack_three.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
    rw [← eval_rename, ← map_rename]
    exact hτ.2 _ ⟨k, _, two_pow_le_ack_three.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact subset_algebraic_closure_transcendence_degree (Subtype.prop _), rfl⟩ pow_four_le_two_pow
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := scaled_transcendence_basis c₀ hc
    exact (pointwise_algebraic_independence_and_height_bound f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.2

theorem cardinality_bound_finite_family_K {n₀ : ℕ} (h₀ : 0 < d₀) (hn : ∀ a, a ^ n ≤ C ^ n * (b * (D * z * d₀) ^ b) → a ≤ n₀) (𝒮 : Finset (Set A))
    (h_reversed_hasse : ∀ W ∈ 𝒮, is_maximal_irreducible_in X (theta_specialization θ) is_toric_image_set V W) : 𝒮.card ≤ n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) := by
  classical
  have := hK.countable_coeff_polynomial_set
  have hD := hK.to_nat_primrec
  have hac := algebraic_closure_is_alg_closed_algebraic_closure_countability_3 K
  have hKc : Countable (positive_valuation_set K) := algebraic_closure_countable_algebraic_closure_countability_3 K
  have h_zeta_in_k : ζ ∈ positive_valuation_set K := mem_algebraicClosure_iff.2
    ⟨_, (Polynomial.monic_X_pow_sub_C (1 : K) hz.ne').ne_zero, by simp [hζ]⟩
  have h_theta_2 := (f.gaussian_sum_period_domain_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hS).2.2
  choose tt h_norm_sq_nonneg using (f.subfield_automorphism_ext _ hKc).2
  have key : ∀ W : 𝒮, ∃ (v : Fin (Fintype.card κ + 1) × κ × Σ w : Fin (Fintype.card κ + 1), Fin w → κ) (p : A), p ∈ X ∧
      unit_avoidance_subset X θ (positive_valuation_set K) p = W ∧ dim X (theta_specialization θ) (sp p) = v.1 ∧ p ∈ {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} ∧
      ¬ level_relation X θ sp {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} p ∧
      ∃ N ≤ b * (D * z * d₀) ^ b, bound_predicate (sp p) N := fun ⟨W, hW⟩ => by
    have hW := h_reversed_hasse W hW
    obtain ⟨p, hp, e⟩ := exists_point_mapping_to_special_set f hM hS hK hV hW
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := ((((f.lie_adjoint_bilinear_forms A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (positive_valuation_set K) hac p hp).2 c₀ hc).2 (dim X (theta_specialization θ) W)).1
      (by rw [e])
    obtain ⟨σ, h_sigma_10, sigma_tendsto⟩ := (f.galois_irred_dim _ hKc).1 _ _ _ hj (h_norm_sq_nonneg _)
    obtain ⟨p', hconj, -⟩ := hS.p_adic_main_theorem σ (h_sigma_10 ζ h_zeta_in_k) p hp
    have e' := (((h_theta_2 σ (h_sigma_10 ζ h_zeta_in_k)).2 p p' hconj).2 _ h_sigma_10).1.trans e
    obtain ⟨-, hp', a, ha, embed_extended_into_augmented⟩ := hconj
    have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun embed_extended_into_augmented c
    have h1 := pointwise_algebraic_independence_and_height_bound f hM hS hz hζ hK hV hb hX hO hd hp' (e' ▸ hW) (by rw [e']) (c₀ := c₀)
      (by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc)) (j := j) (funext fun i => by
        rw [← sigma_tendsto i]
        simp only [Function.comp_apply, proportional_entries_from, hθ, map_div₀]
        exact mul_div_mul_left _ _ ha) (alg_indep_equiv_over_closure.1 (h_norm_sq_nonneg _))
    exact ⟨(⟨_, Nat.lt_succ_of_le (dim_bound_for_special_set f hM (hS.sub _ (hS.least p' hp').1.1).1)⟩, c₀,
      ⟨⟨_, Nat.lt_succ_of_le (dim_bound_for_special_set f hM hW.1)⟩, j⟩), p', hp', e', rfl, h1.1, h1.2.1, h1.2.2.2⟩
  choose v p matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 K_difference_in_span bounded_isotropic_set_cardinality using key
  have hinj : ∀ W W', valid_params_probabilistic_independence_bounds (θ (p W)) (θ (p W')) → W = W' := fun W W' h => Subtype.ext (by
    rw [← matrix_left_inverse, ← matrix_left_inverse]
    exact (((h_theta_2 (RingEquiv.refl ℂ) rfl).2 _ _ ⟨matrix_right_inverse W, matrix_right_inverse W', h⟩).2 _ fun _ _ => rfl).1.symm)
  rw [← Fintype.card_coe]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := v) (fun _ _ => Finset.mem_univ _) n₀ fun u _ => hn _ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [← Finset.card_image_of_injective (f := p) _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩]
    exact hO _ (hV.lead_from_matrix ⊤ (Set.subset_univ _) u.2.1 u.2.2.2 (tt u.2.2.1) fun _ => trivial) u.1 _ _
      (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ ⟨pair_four_eq_neg_2 W, unit_shift_lemma W, bounded_isotropic_set_cardinality W⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg p (hinj i i' h))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ K_difference_in_span W)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun]
    generalize Fintype.card κ = m
    have : ∑ x : Fin (m + 1), m ^ (x : ℕ) ≤ (m + 1) * (m + 1) ^ m := by
      refine (Finset.sum_le_card_nsmul _ _ ((m + 1) ^ m) fun x _ => ?_).trans (by simp)
      exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.1 x.2))
    calc _ ≤ (m + 1) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by gcongr; omega
      _ = _ := by ring

end approximation_growth_bounds.transcendence_degree
