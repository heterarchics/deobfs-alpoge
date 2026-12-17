module

public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
open bounded_height_framework_2.gaussian_theta_transformations.Dual Polynomial NumberField
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main

namespace integral_polynomial_evaluation

theorem eval_preserves_integrality {p : dual_algebraic_closure_Q[X]} (hp : ∀ k, IsIntegral ℤ (p.coeff k)) {x : dual_algebraic_closure_Q} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (p.eval x) := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem (integralClosure ℤ dual_algebraic_closure_Q) fun k _ =>
    Subalgebra.mul_mem _ (hp k) (Subalgebra.pow_mem _ hx k)

theorem mv_eval_integral_membership {G : ℕ} {L : intermediate_field_Q_abelian_variety_classification} {P : MvPolynomial (Fin G) dual_algebraic_closure_Q} (h : coeffs_in_field_and_integral L P) (u₀ : Fin G → ℤ) :
    ring_hom_from_pq u₀ P ∈ L ∧ IsIntegral ℤ (ring_hom_from_pq u₀ P) := by
  rw [ring_hom_from_pq, MvPolynomial.eval_eq]
  refine ⟨L.sum_mem fun d _ => L.mul_mem (h d).1 (L.prod_mem fun i _ => pow_mem (intCast_mem L (u₀ i)) (d i)),
    Subalgebra.sum_mem (integralClosure ℤ dual_algebraic_closure_Q) fun d _ => Subalgebra.mul_mem _ (h d).2
      (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Subalgebra.intCast_mem _ _) _)⟩

theorem coeffs_integral_implies_lifts {f : dual_algebraic_closure_Q[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) :
    f ∈ lifts (algebraMap (integralClosure ℤ dual_algebraic_closure_Q) dual_algebraic_closure_Q) :=
  (lifts_iff_coeff_lifts f).2 fun k => ⟨⟨_, hf k⟩, rfl⟩

theorem integral_root_of_integral_coeffs {f : dual_algebraic_closure_Q[X]} (hm : f.Monic) (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : dual_algebraic_closure_Q}
    (hα : f.IsRoot α) : IsIntegral ℤ α := by
  obtain ⟨F, hF, -, h_measurable_2⟩ := lifts_and_natDegree_eq_and_monic (coeffs_integral_implies_lifts hf) hm
  have : IsIntegral (integralClosure ℤ dual_algebraic_closure_Q) α := ⟨F, h_measurable_2, by rw [← eval_map, hF]; exact hα⟩
  exact isIntegral_trans α this

theorem quotient_by_linear_factor_integral {f : dual_algebraic_closure_Q[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : dual_algebraic_closure_Q}
    (hα : IsIntegral ℤ α) (k : ℕ) : IsIntegral ℤ ((f /ₘ (X - C α)).coeff k) := by
  obtain ⟨F, hF⟩ := coeffs_integral_implies_lifts hf
  rw [coe_mapRingHom] at hF
  have : f /ₘ (X - C α) = (F /ₘ (X - C ⟨α, hα⟩)).map (algebraMap (integralClosure ℤ dual_algebraic_closure_Q) dual_algebraic_closure_Q) := by
    rw [map_divByMonic _ (monic_X_sub_C _), hF]
    simp
  rw [this, coeff_map]
  exact ((F /ₘ (X - C ⟨α, hα⟩)).coeff k).2

open scoped Classical in
theorem root_sum_with_weights {E : Type} [Field E] (φ ψ : dual_algebraic_closure_Q →+* E) {f : dual_algebraic_closure_Q[X]} {α s : dual_algebraic_closure_Q} (hα : f.IsRoot α)
    (hs : f.derivative.eval α * s = 1) (hφψ : ∀ k, φ (f.coeff k) = ψ (f.coeff k)) :
    ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ ((f /ₘ (X - C α)).coeff k * s) =
      if φ α = ψ α then 1 else 0 := by
  set q := f /ₘ (X - C α) with hq
  have hf : (X - C α) * q = f := mul_divByMonic_eq_iff_isRoot.2 hα
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; simp at hs
  have total_coeff_degree : q.natDegree < f.natDegree := by
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root rational_in_zmultiples_implies_zero hα)
    rw [hq, natDegree_divByMonic f (monic_X_sub_C α), natDegree_X_sub_C]
    omega
  have hsum : ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ (q.coeff k * s) = (q.map ψ).eval (φ α) * ψ s := by
    rw [eval_eq_sum_range' (natDegree_map_le.trans_lt total_coeff_degree), Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun k => (q.map ψ).coeff k * φ α ^ k * ψ s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_map, map_pow, map_mul]
    ring
  rw [hsum]
  split_ifs with h
  · have eval_eq_deriv : q.eval α = f.derivative.eval α := by
      rw [← hf, derivative_mul]
      simp
    rw [h, eval_map, eval₂_at_apply, eval_eq_deriv, ← map_mul, hs, map_one]
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : f.map ψ = f.map φ := by
      ext k
      rw [coeff_map, coeff_map, hφψ]
    have hz : (f.map ψ).eval (φ α) = 0 := by
      rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, eval_map, eval₂_at_apply, hα.eq_zero, map_zero]
    rw [← hf, Polynomial.map_mul, eval_mul] at hz
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hz
    rw [(mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 h), zero_mul]

theorem split_algebra_map_by_predicate {E : Type} [CommRing E] (φ ψ : dual_algebraic_closure_Q →+* E) {J R : Type} [Fintype J] [Fintype R] [DecidableEq R]
    {κ : R → Type} [∀ x, Fintype (κ x)] (θ θ' : J → dual_algebraic_closure_Q) (A B : ∀ x, κ x → dual_algebraic_closure_Q) :
    ∑ p : J × (∀ x, κ x), φ (θ p.1 * ∏ x, A x (p.2 x)) * ψ (θ' p.1 * ∏ x, B x (p.2 x)) =
      (∑ j, φ (θ j) * ψ (θ' j)) * ∏ x, ∑ k, φ (A x k) * ψ (B x k) := by
  rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_prod, Finset.prod_mul_distrib]
  ring

variable [Algebra dual_algebraic_closure_Q ℂ]

def fixed_subfield_of_ring_equiv (σ : ℂ ≃+* ℂ) : IntermediateField ℚ dual_algebraic_closure_Q :=
  (RingHom.eqLocusField ((σ : ℂ →+* ℂ).comp (algebraMap dual_algebraic_closure_Q ℂ)) (algebraMap dual_algebraic_closure_Q ℂ)).toIntermediateField
    fun q => by simp [RingHom.eqLocusField]

theorem mem_fixed_subfield_iff {σ : ℂ ≃+* ℂ} {y : dual_algebraic_closure_Q} : y ∈ fixed_subfield_of_ring_equiv σ ↔ σ (algebraMap dual_algebraic_closure_Q ℂ y) = algebraMap dual_algebraic_closure_Q ℂ y :=
  Iff.rfl

theorem approximation_divisibility_monotone {L : intermediate_field_Q_abelian_variety_classification} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → dual_algebraic_closure_Q}
    (h : integral_duality_condition L m θ θ') (hm : m ∣ m') : integral_duality_condition L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.rational_linear_map_integrality j).1, (h.rational_linear_map_integrality j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.rational_linear_map_integrality j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := dual_algebraic_closure_Q) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem dual_basis_extension_via_roots {L L' : intermediate_field_Q_abelian_variety_classification} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → dual_algebraic_closure_Q} (hd : integral_duality_condition L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → dual_algebraic_closure_Q[X]) (α s : R → dual_algebraic_closure_Q) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (existence_n_tau : L ≤ L')
    (term_meufri : ∀ x, α x ∈ L')
    (hfix : ∀ σ, is_g_invariant_measurable σ L → (∀ x, σ (algebraMap dual_algebraic_closure_Q ℂ (α x)) = algebraMap dual_algebraic_closure_Q ℂ (α x)) → is_g_invariant_measurable σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ threshold_val : J' → dual_algebraic_closure_Q), integral_duality_condition L' (m * n ^ Fintype.card R) ϑ threshold_val := by
  have h_all_integral : ∀ x, IsIntegral ℤ (α x) := fun x => integral_root_of_integral_coeffs (hm x) (fun k => (hf x k).2) (hα x)
  set A : ∀ x, Fin (f x).natDegree → dual_algebraic_closure_Q := fun x k => α x ^ (k : ℕ)
  set B : ∀ x, Fin (f x).natDegree → dual_algebraic_closure_Q := fun x k => (f x /ₘ (X - C (α x))).coeff k * s x
  refine ⟨J × ((x : R) → Fin (f x).natDegree), inferInstance, fun p => θ p.1 * ∏ x, A x (p.2 x),
    fun p => θ' p.1 * ∏ x, B x (p.2 x), ⟨fun p => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact L'.mul_mem (existence_n_tau (hd.rational_linear_map_integrality p.1).1) (prod_mem fun x _ => pow_mem (term_meufri x) _)
  · exact (hd.rational_linear_map_integrality p.1).2.1.mul (IsIntegral.prod _ fun x _ => (h_all_integral x).pow _)
  · have key : ((m * n ^ Fintype.card R : ℕ) : dual_algebraic_closure_Q) * (θ' p.1 * ∏ x, B x (p.2 x)) =
        (m * θ' p.1) * ∏ x, (f x /ₘ (X - C (α x))).coeff (p.2 x) * (n * s x) := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    rw [key]
    exact (hd.rational_linear_map_integrality p.1).2.2.mul (IsIntegral.prod _ fun x _ =>
      (quotient_by_linear_factor_integral (fun k => (hf x k).2) (h_all_integral x) _).mul (hns x))
  · have := split_algebra_map_by_predicate (RingHom.id dual_algebraic_closure_Q) (RingHom.id dual_algebraic_closure_Q) θ θ' A B
    simp only [RingHom.id_apply] at this
    rw [this, hd.one, one_mul]
    refine Finset.prod_eq_one fun x _ => ?_
    simpa using root_sum_with_weights (RingHom.id dual_algebraic_closure_Q) (RingHom.id dual_algebraic_closure_Q) (hα x) (hs x) fun k => rfl
  · intro σ hσ
    have := split_algebra_map_by_predicate ((σ : ℂ →+* ℂ).comp (algebraMap dual_algebraic_closure_Q ℂ)) (algebraMap dual_algebraic_closure_Q ℂ) θ θ' A B
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [this]
    by_cases hL : is_g_invariant_measurable σ L
    · obtain ⟨x, hx⟩ : ∃ x, σ (algebraMap dual_algebraic_closure_Q ℂ (α x)) ≠ algebraMap dual_algebraic_closure_Q ℂ (α x) := by
        by_contra! h
        exact hσ (hfix σ hL h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
      simpa [A, B, hx] using root_sum_with_weights ((σ : ℂ →+* ℂ).comp (algebraMap dual_algebraic_closure_Q ℂ)) (algebraMap dual_algebraic_closure_Q ℂ) (hα x) (hs x)
        fun k => hL ⟨_, (hf x k).1⟩
    · rw [hd.zero σ hL, zero_mul]

end integral_polynomial_evaluation

open integral_polynomial_evaluation

theorem conjecture_a_implies_conjecture_b : discriminant_factorization_exists → extended_discriminant_factorization := by
  intro hbase _ L _ ι _ G δ n u₀ l Φ hn hΦ
  classical
  obtain ⟨J, _, θ, θ', hd⟩ := hbase L
  choose a b r hab heq log_height_division_bound using fun i => (hΦ i).simple
  choose c hc derivation_valuation_transfer_from_hypotheses using log_height_division_bound
  set f : ι → dual_algebraic_closure_Q[X] := fun i => (Φ i).map (ring_hom_from_pq u₀) with hf_def
  have hn' : (n : dual_algebraic_closure_Q) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : ∀ i, (f i).Monic := fun i => (hΦ i).monic.map _
  have hf : ∀ i k, (f i).coeff k ∈ L ∧ IsIntegral ℤ ((f i).coeff k) := fun i k => by
    rw [hf_def, coeff_map]
    exact mv_eval_integral_membership ((hΦ i).rational_linear_map_integrality.2 k) u₀
  have h_linear_comb_integral : ∀ i k, IsIntegral ℤ (((b i).map (ring_hom_from_pq u₀)).coeff k) := fun i k => by
    rw [coeff_map]
    exact (mv_eval_integral_membership (hab i k).2 u₀).2
  have hbf : ∀ i α, (f i).IsRoot α →
      ((b i).map (ring_hom_from_pq u₀)).eval α * (f i).derivative.eval α = ring_hom_from_pq u₀ (r i) := by
    intro i α hα
    have h := congrArg (fun P => (P.map (ring_hom_from_pq u₀)).eval α) (heq i)
    have h0 : ((Φ i).map (ring_hom_from_pq u₀)).eval α = 0 := hα
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, map_C, eval_add, eval_mul, eval_C, h0,
      mul_zero, zero_add] at h
    exact h
  have bounded_integral_power_and_root : ∀ i α, α ∈ (f i).roots.toFinset ↔ (f i).IsRoot α := fun i α => by
    rw [Multiset.mem_toFinset, mem_roots (hm i).ne_zero]
  set S : Finset dual_algebraic_closure_Q := Finset.univ.biUnion fun i => (f i).roots.toFinset
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set dual_algebraic_closure_Q)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L' : intermediate_field_Q_abelian_variety_classification := L ⊔ IntermediateField.adjoin ℚ (S : Set dual_algebraic_closure_Q)
  have : NumberField L' := { }
  have root_in_l : ∀ i α, (f i).IsRoot α → α ∈ L' := fun i α h => (le_sup_right : _ ≤ L')
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (bounded_integral_power_and_root i α).2 h⟩))
  let R := Σ i : ι, {α // α ∈ (f i).roots.toFinset}
  have hcard : Fintype.card R ≤ Fintype.card ι * δ := by
    rw [Fintype.card_sigma]
    calc ∑ i, Fintype.card {α // α ∈ (f i).roots.toFinset} ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_coe]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hΦ i).degree))
      _ = Fintype.card ι * δ := by simp
  have hs : ∀ x : R, (f x.1).derivative.eval (x.2 : dual_algebraic_closure_Q) *
      (((b x.1).map (ring_hom_from_pq u₀)).eval (x.2 : dual_algebraic_closure_Q) * c x.1 / n) = 1 := by
    rintro ⟨i, α, hα⟩
    have h1 := hbf i α ((bounded_integral_power_and_root i α).1 hα)
    calc (f i).derivative.eval α * (((b i).map (ring_hom_from_pq u₀)).eval α * c i / n)
        = ((b i).map (ring_hom_from_pq u₀)).eval α * (f i).derivative.eval α * c i / n := by ring
      _ = 1 := by rw [h1, derivation_valuation_transfer_from_hypotheses i, div_self hn']
  have hns : ∀ x : R, IsIntegral ℤ ((n : dual_algebraic_closure_Q) * (((b x.1).map (ring_hom_from_pq u₀)).eval (x.2 : dual_algebraic_closure_Q) * c x.1 / n)) := by
    rintro ⟨i, α, hα⟩
    have h2 : (n : dual_algebraic_closure_Q) * (((b i).map (ring_hom_from_pq u₀)).eval α * c i / n) = ((b i).map (ring_hom_from_pq u₀)).eval α * c i := by
      field_simp
    rw [h2]
    exact (eval_preserves_integrality (h_linear_comb_integral i) (integral_root_of_integral_coeffs (hm i) (fun k => (hf i k).2) ((bounded_integral_power_and_root i α).1 hα))).mul (hc i)
  have hfix : ∀ σ, is_g_invariant_measurable σ L → (∀ x : R, σ (algebraMap dual_algebraic_closure_Q ℂ x.2) = algebraMap dual_algebraic_closure_Q ℂ x.2) → is_g_invariant_measurable σ L' := by
    intro σ hL hR
    have hle : L' ≤ fixed_subfield_of_ring_equiv σ := sup_le (fun y hy => hL ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.2 fun y hy => by
      obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
      exact mem_fixed_subfield_iff.2 (hR ⟨i, y, hy⟩))
    exact fun y => hle y.2
  obtain ⟨J', _, ϑ, threshold_val, hd'⟩ := dual_basis_extension_via_roots (L' := L') (n := n) hd (R := R) (fun x => f x.1) (fun x => (x.2 : dual_algebraic_closure_Q))
    (fun x => ((b x.1).map (ring_hom_from_pq u₀)).eval (x.2 : dual_algebraic_closure_Q) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (bounded_integral_power_and_root _ _).1 x.2.2) hs hns le_sup_left (fun x => root_in_l _ _ ((bounded_integral_power_and_root _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, threshold_val, le_sup_left, root_in_l,
    approximation_divisibility_monotone hd' (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
