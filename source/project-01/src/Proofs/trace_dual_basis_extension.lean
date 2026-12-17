module
public import Proofs.hermitian_ring_endomorphism
public import Proofs.integral_coefficients

@[expose] public section

noncomputable section
open bounded_height_framework_2.gaussian_theta_transformations.Dual NumberField Module
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open integral_polynomial_evaluation
open scoped nonZeroDivisors

theorem exists_map_global (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    ∃ (n : ℕ) (θ θ' : Fin n → L), (∀ j, IsIntegral ℤ (θ j) ∧
      IsIntegral ℤ ((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) : L) * θ' j)) ∧
        ∀ x, ∑ j, Algebra.trace K L (θ' j * x) • θ j = x := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (𝓞 K) (𝓞 L)
  have := Module.finitePresentation_of_finite (𝓞 K) (𝓞 L)
  have := Module.Flat.projective_of_finitePresentation (R := 𝓞 K) (M := 𝓞 L)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f .id hf
  have := IsIntegralClosure.isLocalization (𝓞 K) K L (𝓞 L)
  have change := IsLocalizedModule.isBaseChange (𝓞 K)⁰ K (IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L).toLinearMap
  choose θ' h_theta_5 using fun j => ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).surjective
    (change.lift (Algebra.linearMap (𝓞 K) K ∘ₗ .proj j ∘ₗ s))
  have value (j) (y : 𝓞 L) : Algebra.trace K L (θ' j * y) = s y j :=
    (LinearMap.congr_fun (h_theta_5 j) _).trans (change.lift_eq _ y)
  refine ⟨n, fun j => f (Pi.single j 1), θ', fun j => ⟨RingOfIntegers.isIntegral_coe _, ?_⟩, fun x => ?_⟩
  · have mem : (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) : L) ∈ 1 / Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L) := by
      rw [← coeSubmodule_differentIdeal (𝓞 K) K (𝓞 L)]
      exact ⟨_, Ideal.absNorm_mem _, by simp⟩
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 (Submodule.mem_div_iff_forall_mul_mem.1 mem (θ' j)
      (Submodule.mem_traceDual.2 fun a ha => (Submodule.mem_one.1 ha).elim fun y e => e ▸ ⟨_, (value j y).symm⟩))
    exact hy ▸ RingOfIntegers.isIntegral_coe y
  · induction x using change.inductionOn with
    | tmul y =>
      have e := congrArg (algebraMap (𝓞 L) L) ((LinearMap.pi_apply_eq_sum_univ f (s y)).symm.trans
        (LinearMap.congr_fun hs y))
      rw [map_sum] at e
      refine (Finset.sum_congr rfl fun j _ => (congrArg (· • _) (value j y)).trans ?_).trans e
      rw [show (fun i => if j = i then 1 else 0) = (Pi.single j 1 : Fin n → 𝓞 K) from funext fun i => by
        simp [Pi.single_apply, eq_comm], Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    | smul c x h => simp only [mul_smul_comm, map_smul, smul_assoc, ← Finset.smul_sum, h]
    | add x y h h' => simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, h, h']

open Classical in
theorem supported_on_finset_sum_eq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} {θ θ' : Fin n → L}
    (dual : ∀ x, ∑ j, Algebra.trace K L (θ' j * x) • θ j = x) (φ ψ : L →+* ℂ)
    (h : ∀ c, φ (algebraMap K L c) = ψ (algebraMap K L c)) : ∑ j, φ (θ j) * ψ (θ' j) = if φ = ψ then 1 else 0 := by
  let := (ψ.comp (algebraMap K L)).toAlgebra
  let φ' : L →ₐ[K] ℂ := ⟨φ, h⟩
  refine (sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap K L ℂ)
    (fun χ => ∑ j, φ' (θ j) * χ (θ' j) - if φ' = χ then 1 else 0) (LinearMap.ext fun x => ?_) ⟨ψ, fun _ => rfl⟩)).trans
      (if_congr (AlgHom.ext_iff.trans RingHom.ext_iff.symm) rfl rfl)
  have e := congrArg φ' (dual x)
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, trace_eq_sum_embeddings ℂ, Finset.sum_mul] at e
  rw [Finset.sum_comm] at e
  simpa [sub_smul, Finset.sum_mul, Finset.mul_sum, sub_eq_zero, mul_comm, mul_left_comm] using e

variable [Algebra dual_algebraic_closure_Q ℂ] {K : intermediate_field_Q_abelian_variety_classification}

variable (K) in
structure dual_basis_structure_valuation_extension_main_theorems (L : intermediate_field_Q_abelian_variety_classification) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → dual_algebraic_closure_Q) : Prop where
  rational_linear_map_integrality : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, is_g_invariant_measurable σ K → ¬is_g_invariant_measurable σ L → ∑ j, σ (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * algebraMap dual_algebraic_closure_Q ℂ (θ' j) = 0

theorem exists_dual_basis_with_log_bound {L : intermediate_field_Q_abelian_variety_classification} [NumberField K] [NumberField L] (le : K ≤ L) :
    ∃ (m n : ℕ) (θ θ' : Fin n → dual_algebraic_closure_Q), m ≠ 0 ∧ dual_basis_structure_valuation_extension_main_theorems K L m θ θ' ∧ Real.log m =
      finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) := by
  classical
  let := (IntermediateField.inclusion le).toRingHom.toAlgebra
  obtain ⟨n, θ, θ', rational_linear_map_integrality, dual⟩ := exists_map_global K L
  have is_scalar_tower_map := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have m₀ := left_ne_zero_of_mul (is_scalar_tower_map ▸ Int.natAbs_ne_zero.2 (discr_ne_zero L))
  refine ⟨_, n, fun j => θ j, fun j => θ' j, m₀, ⟨fun j => ⟨(θ j).2, (rational_linear_map_integrality j).1.algebraMap (B := dual_algebraic_closure_Q),
    by simpa using (rational_linear_map_integrality j).2.algebraMap (B := dual_algebraic_closure_Q)⟩, (algebraMap dual_algebraic_closure_Q ℂ).injective ?_, fun σ hK hL =>
      (supported_on_finset_sum_eq dual ((σ : ℂ →+* ℂ).comp (lift_to_extended_index L)) (lift_to_extended_index L) hK).trans (if_neg fun e => hL fun c => RingHom.congr_fun e c)⟩, ?_⟩
  · simpa using supported_on_finset_sum_eq dual (lift_to_extended_index L) (lift_to_extended_index L) fun _ => rfl
  have e := congrArg (fun x : ℕ => Real.log x) is_scalar_tower_map
  have K₀ : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have L₀ : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] at e
  rw [e, Real.log_mul (Nat.cast_ne_zero.2 m₀) (by simp [discr_ne_zero]), Real.log_pow, ← finrank_mul_finrank ℚ K L]
  push_cast
  field_simp
  ring

section
open Polynomial

theorem dual_basis_structure_valuation_extension_main_theorems.val_aeval_dvd {L : intermediate_field_Q_abelian_variety_classification} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → dual_algebraic_closure_Q}
    (h : dual_basis_structure_valuation_extension_main_theorems K L m θ θ') (hm : m ∣ m') : dual_basis_structure_valuation_extension_main_theorems K L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.rational_linear_map_integrality j).1, (h.rational_linear_map_integrality j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.rational_linear_map_integrality j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := dual_algebraic_closure_Q) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem dual_basis_structure_valuation_extension_main_theorems.dual_basis_extension_via_roots {L L' : intermediate_field_Q_abelian_variety_classification} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → dual_algebraic_closure_Q} (hd : dual_basis_structure_valuation_extension_main_theorems K L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → dual_algebraic_closure_Q[X]) (α s : R → dual_algebraic_closure_Q) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (existence_n_tau : L ≤ L')
    (term_meufri : ∀ x, α x ∈ L')
    (hfix : ∀ σ, is_g_invariant_measurable σ L → (∀ x, σ (algebraMap dual_algebraic_closure_Q ℂ (α x)) = algebraMap dual_algebraic_closure_Q ℂ (α x)) → is_g_invariant_measurable σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ threshold_val : J' → dual_algebraic_closure_Q), dual_basis_structure_valuation_extension_main_theorems K L' (m * n ^ Fintype.card R) ϑ threshold_val := by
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
  · intro σ hK hσ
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
    · rw [hd.zero σ hK hL, zero_mul]

theorem dual_basis_structure_valuation_extension_main_theorems.cons_zero_extend {L : intermediate_field_Q_abelian_variety_classification} [NumberField L] {m : ℕ} {J : Type} [Fintype J] {θ θ' : J → dual_algebraic_closure_Q}
    (hd : dual_basis_structure_valuation_extension_main_theorems K L m θ θ') {ι : Type} [Fintype ι] {G δ n : ℕ} {u₀} {l : ι → MvPolynomial (Fin G) dual_algebraic_closure_Q}
    {Φ : ι → _} (hn : n ≠ 0) (hΦ : ∀ i, good_polynomial_structure_valuation_extension_main_theorems L δ n u₀ (l i) (Φ i)) :
    ∃ (L' : intermediate_field_Q_abelian_variety_classification) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → dual_algebraic_closure_Q), L ≤ L' ∧
      (∀ i α, ((Φ i).map (ring_hom_from_pq u₀)).IsRoot α → α ∈ L') ∧ dual_basis_structure_valuation_extension_main_theorems K L' (m * n ^ (Fintype.card ι * δ)) θ θ' := by
  classical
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
  obtain ⟨J', _, ϑ, threshold_val, hd'⟩ := hd.dual_basis_extension_via_roots (L' := L') (n := n) (R := R) (fun x => f x.1) (fun x => (x.2 : dual_algebraic_closure_Q))
    (fun x => ((b x.1).map (ring_hom_from_pq u₀)).eval (x.2 : dual_algebraic_closure_Q) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (bounded_integral_power_and_root _ _).1 x.2.2) hs hns le_sup_left (fun x => root_in_l _ _ ((bounded_integral_power_and_root _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, threshold_val, le_sup_left, root_in_l,
    hd'.val_aeval_dvd (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end

open MvPolynomial in
theorem dual_basis_structure_valuation_extension_main_theorems.conjugate_pairwise_independent {L : intermediate_field_Q_abelian_variety_classification} {m : ℕ} {J I R : Type} [Fintype J] [Fintype R] {θ θ' : J → dual_algebraic_closure_Q}
    (hd : dual_basis_structure_valuation_extension_main_theorems K L m θ θ') {T : I × J → ℂ} (τ : R → ℂ ≃+* ℂ) (hT : AlgebraicIndependent dual_algebraic_closure_Q T)
    (hK : ∀ r r', is_g_invariant_measurable ((τ r')⁻¹ * τ r) K) (hτ : ∀ r r', is_g_invariant_measurable ((τ r')⁻¹ * τ r) L → r = r') :
    AlgebraicIndependent dual_algebraic_closure_Q fun a : R × I => ∑ j, τ a.1 (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * T (a.2, j) := by
  classical
  choose c hc using fun (r : R) (j : J) => ring_endomorphism_algebraic_image.ring_endomorphism_preserves_algebraic_image (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => ring_endomorphism_algebraic_image.ring_endomorphism_preserves_algebraic_image (τ r) (θ' j)
  have h_matrix_identity_2 : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap dual_algebraic_closure_Q ℂ).injective
    have hsum : algebraMap dual_algebraic_closure_Q ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * algebraMap dual_algebraic_closure_Q ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ (hK r r') fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) dual_algebraic_closure_Q := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] MvPolynomial (R × I) dual_algebraic_closure_Q :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id dual_algebraic_closure_Q _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h_matrix_identity_2]
    simp
  have hY : AlgebraicIndependent dual_algebraic_closure_Q Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert map_commutes_homogeneous_component_linear_forms_and_integrality_conditions using 1
  ext a
  simp [Y, map_sum, hc]

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
