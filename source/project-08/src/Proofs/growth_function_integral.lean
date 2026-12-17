module
public import Proofs.minpoly_height_transfer
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family.auxiliary_transfer_statement
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem g_lower_bound_double {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 * b ≤ (b + 2) ^ 2 := by nlinarith
  exact (h2.trans h1).trans (hG.2 b)

theorem iterate_grow_fun_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (Function.id_le_iterate_of_id_le (fun x => growth_function_lower_bound_b hG x) k b'))

theorem eval_vanishes_monotone {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

theorem pred_holds_for_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  simpa using polynomial_l1_norm_height.int_coeff_bounded (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem aeval_ring_hom_commute_growth_function_integral_condition {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (t : σ → A)
    (Q : MvPolynomial σ ℤ) : aeval (fun i => φ (t i)) Q = φ (aeval t Q) :=
  (comp_aeval_apply t φ.toIntAlgHom Q).symm

theorem integral_condition_ring_hom_map {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H
      = aeval (fun o : Option τ => φ (o.elim x y)) H := by
        refine congrArg (fun t => aeval t H) (funext fun o => ?_); cases o <;> rfl
    _ = 0 := by rw [aeval_ring_hom_commute_growth_function_integral_condition, hz, map_zero]

theorem val_respects_aeval {K F σ : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (t : σ → K) (ht : ∀ i, t i ∈ z.A)
    (Q : MvPolynomial σ ℤ) : aeval t Q ∈ z.A ∧ z.val (aeval t Q) = aeval (fun i => z.val (t i)) Q := by
  let t' : σ → z.A := fun i => ⟨t i, ht i⟩
  have h1 : z.A.subtype (aeval t' Q) = aeval t Q := (aeval_ring_hom_commute_growth_function_integral_condition z.A.subtype t' Q).symm
  have complex_sign_to_zmod2 : ∀ a : z.A, z.val a = z.φ a := fun a => by
    simp [valuation_data_diophantine_approximation_framework_2.val, a.2]
  refine ⟨h1 ▸ (aeval t' Q).2, ?_⟩
  rw [← h1, show z.A.subtype (aeval t' Q) = ((aeval t' Q : z.A) : K) from rfl, complex_sign_to_zmod2, ← aeval_ring_hom_commute_growth_function_integral_condition]
  exact congrArg (fun t => aeval t Q) (funext fun i => (complex_sign_to_zmod2 (t' i)).symm)

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  simpa using (val_respects_aeval z (fun i : Empty => i.elim) (fun i => i.elim) 0).2

theorem option_sum_elim_compose {σ S : Type} (s : σ → S) (y : S) :
    (fun o : Option σ => o.elim y s) ∘ (Sum.elim some fun _ : Unit => none) = Sum.elim s fun _ => y := by
  funext j
  rcases j with k | ⟨⟩ <;> rfl

theorem optionEquivLeft_eval_aeval_growth_function_integral_condition {σ S : Type} [CommRing S] (s : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ R).map (aeval s).toRingHom).eval x = aeval (fun o => o.elim x s) R := by
  rw [Polynomial.eval_map]
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp_all [Polynomial.eval₂_add]
  | mul_X p n hp => cases n <;> simp_all [optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem optionEquivLeft_pderiv_derivative {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    cases n <;> simp [hp, Derivation.leibniz, pderiv_X, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul] <;> ring

theorem pderiv_aeval_sum_elim_chain_rule {σ μ F : Type} [Field F] (a : σ → F) (i l : μ) (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    pderiv l (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim (fun k => C (a k)) fun _ => X i) (pderiv (.inr ()) Q) * pderiv l (X i : MvPolynomial μ F) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul]
  | mul_X p n hp =>
    rcases n with k | ⟨⟩
    · simp [hp, Derivation.leibniz, pderiv_X]
      ring
    · simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> ring

theorem aeval_aeval_sum_elim_composition {σ μ F : Type} [Field F] (a : σ → F) (i : μ) (x : μ → F)
    (Q : MvPolynomial (σ ⊕ Unit) ℤ) :
    aeval x (aeval (Sum.elim (fun k => C (a k)) fun _ => X i) Q : MvPolynomial μ F) =
      aeval (Sum.elim a fun _ => x i) Q := by
  refine ((aeval_ring_hom_commute_growth_function_integral_condition (aeval x : MvPolynomial μ F →ₐ[F] F).toRingHom
    (Sum.elim (fun k => C (a k)) fun _ => X i) Q).symm.trans ?_)
  refine congrArg (fun t => aeval t Q) (funext fun j => ?_)
  rcases j with k | ⟨⟩ <;> simp

end bounded_height_framework.V.height_bound_framework_2.weighted_family.auxiliary_transfer_statement

namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup.weighted_family bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
  bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain bounded_height_framework.V.height_bound_framework_2.weighted_family.auxiliary_transfer_statement
open Fintype (card)

theorem order_simple_implication_result : lift_implies_transfer := by
  intro dual ext lift G G' hGG' f_is_additive root X g μ F _ _ _ x f hX hf bounded_integral_power_and_root hμ
  classical
  have hG := hGG'.1
  obtain ⟨-, h_intro_var_42, -, -, h_extra_param, -, -, -, h_valuation_norm, -⟩ := f_is_additive
  obtain ⟨hind, -, htop, hcard, hcs, hws, hTs⟩ := hX
  obtain ⟨hermitian_matrix_eq, h_w_ne_zero, h_mem_3⟩ := X.mem
  let z₀ : valuation_data_diophantine_approximation_framework_2 X.K F := ⟨X.z.A, (Rat.castHom F).comp X.z.φ⟩
  have hz₀ : ∀ y, z₀.val y = (X.z.val y : F) := by
    intro y
    by_cases hy : y ∈ X.z.A
    · simp [valuation_data_diophantine_approximation_framework_2.val, hy, z₀]
    · simp [valuation_data_diophantine_approximation_framework_2.val, hy, z₀]
  have h_forall_i_2 : Subfield.closure (z₀.A : Set X.K) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    have ha : a ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
    have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ Subfield.closure (X.z.A : Set X.K) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
      · rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · exact Subfield.subset_closure (hermitian_matrix_eq k)
      · exact Subfield.subset_closure (h_w_ne_zero k)
    exact hle ha
  let ρ : μ → MvPolynomial (X.ι ⊕ μ) ℤ := fun l => rename (Sum.map id fun _ => l) (f l)
  have diophantine_last : ∀ l, subst (z₀.val ∘ X.w) (ρ l) =
      aeval (Sum.elim (fun k => C (z₀.val (X.w k))) fun _ => MvPolynomial.X l) (f l) := by
    intro l
    simp only [subst, ρ, aeval_rename]
    refine congrArg (fun t => aeval t (f l)) (funext fun j => ?_)
    rcases j with k | ⟨⟩ <;> rfl
  have het : jacobian_nondegeneracy_algebraic_independence_bounding (∅ : Finset μ) (fun i => subst (z₀.val ∘ X.w) (ρ i)) x := by
    refine ⟨fun i _ => ?_, fun v _ boolean_component_weight => ?_⟩
    · beta_reduce
      rw [diophantine_last, aeval_aeval_sum_elim_composition]
      simpa only [hz₀] using (bounded_integral_power_and_root i).1
    · funext i
      have h := boolean_component_weight i (Finset.notMem_empty i)
      simp only [diophantine_last, pderiv_aeval_sum_elim_chain_rule, map_mul, pderiv_X] at h
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm])
        (fun hi => absurd (Finset.mem_univ i) hi)] at h
      simp only [Pi.single_eq_same, map_one, mul_one, aeval_aeval_sum_elim_composition, hz₀] at h
      exact (mul_eq_zero.1 h).resolve_right (bounded_integral_power_and_root i).2
  obtain ⟨K₁, _, _, x', z, hloc, h_local_bound, hx', hrel, -, hadj⟩ :=
    lift X.K F X.ι μ z₀ X.w ∅ ρ x h_w_ne_zero h_forall_i_2 het
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap X.K K₁).injective
  have algebra_map_mem : ∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = (X.z.val y : F) :=
    fun y hy => ⟨(h_local_bound y hy).1, (h_local_bound y hy).2.trans (hz₀ y)⟩
  have h_alg_extension_eq : ∀ l, aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => x' l) (f l) = 0 := by
    intro l
    have h := hrel l (Finset.notMem_empty l)
    simp only [ρ, aeval_rename] at h
    exact (congrArg (fun t => aeval t (f l)) (funext fun j => by rcases j with k | ⟨⟩ <;> rfl)).trans h
  let W : μ → Polynomial (MvPolynomial X.ι ℤ) := fun l =>
    optionEquivLeft ℤ X.ι (rename (Sum.elim some fun _ => none) (f l))
  have hW : ∀ l, bounded_univariate_poly_of_mv g (W l) := fun l =>
    polynomial_l1_norm_height.gheight_optionEquivLeft (polynomial_l1_norm_height.rename_height (hf l) _)
  have he : Function.Injective (Sum.elim some fun _ => none : X.ι ⊕ Unit → Option X.ι) := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h <;> simp_all
  have hpd : ∀ Q : MvPolynomial (X.ι ⊕ Unit) ℤ, pderiv none (rename (Sum.elim some fun _ => none) Q) =
      rename (Sum.elim some fun _ => none) (pderiv (.inr ()) Q) := fun Q => pderiv_rename he (Sum.inr ()) Q
  let P : μ → Polynomial K₁ := fun l => (W l).map (aeval fun k => algebraMap X.K K₁ (X.w k)).toRingHom
  have eval_product_eq : ∀ l y, (P l).eval y = aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (f l) := by
    intro l y
    rw [optionEquivLeft_eval_aeval_growth_function_integral_condition, aeval_rename, option_sum_elim_compose]
  have deriv_eval : ∀ l y, (P l).derivative.eval y =
      aeval (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) fun _ => y) (pderiv (.inr ()) (f l)) := by
    intro l y
    rw [Polynomial.derivative_map, ← optionEquivLeft_pderiv_derivative, hpd, optionEquivLeft_eval_aeval_growth_function_integral_condition, aeval_rename,
      option_sum_elim_compose]
  have elim_mem_z_a : ∀ l (j : X.ι ⊕ Unit), Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j ∈ z.A := by
    intro l j
    rcases j with k | ⟨⟩
    exacts [(algebra_map_mem _ (h_w_ne_zero k)).1, (hx' l).1]
  have function_eq : ∀ l, (fun j : X.ι ⊕ Unit => z.val (Sum.elim (fun k => algebraMap X.K K₁ (X.w k)) (fun _ => x' l) j)) =
      Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l := by
    intro l
    funext j
    rcases j with k | ⟨⟩
    exacts [(algebra_map_mem _ (h_w_ne_zero k)).2, (hx' l).2]
  have hP : ∀ l, P l ≠ 0 := by
    intro l h0
    have h1 := deriv_eval l (x' l)
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at h1
    have h2 := (val_respects_aeval z _ (elim_mem_z_a l) (pderiv (.inr ()) (f l))).2
    rw [← h1, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, function_eq] at h2
    exact (bounded_integral_power_and_root l).2 h2.symm
  let P₀ : μ → Polynomial X.K := fun l => (W l).map (aeval X.w).toRingHom
  have map_sigma_eq : ∀ l, (P₀ l).map (algebraMap X.K K₁) = P l := by
    intro l
    simp only [P₀, P, Polynomial.map_map]
    exact congrArg (fun φ => (W l).map φ) (RingHom.ext fun q => (aeval_ring_hom_commute_growth_function_integral_condition _ X.w q).symm)
  have h_is_algebraic_4 : ∀ l, IsAlgebraic X.K (x' l) := by
    intro l
    refine ⟨P₀ l, fun h => hP l ?_, ?_⟩
    · rw [← map_sigma_eq, h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_sigma_eq, eval_product_eq]
      exact h_alg_extension_eq l
  let E₁ : alg_indep_data_algebraic_independence_bounding := @alg_indep_data_algebraic_independence_bounding.mk K₁ _ _ (Fin X.m ⊕ Fin X.s) _ (algebraMap X.K K₁ ∘ X.y)
    (hind.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective)
  have h_coset_eq : ∀ k, bounded_dependence_with_constant g E₁.y (algebraMap X.K K₁ (X.w k)) := fun k => integral_condition_ring_hom_map _ (hws k)
  have witness_4 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have bounded_dependence : ∀ l, bounded_dependence_with_constant (G (G g)) E₁.y (x' l) := by
    intro l
    refine root E₁ (G g) (P l) (x' l) (witness_4.trans (growth_function_lower_bound_b hG g)) (hP l)
      (Polynomial.natDegree_map_le.trans ((hW l).1.trans (growth_function_lower_bound_b hG g))) (fun k => ?_) ?_
    · rw [Polynomial.coeff_map]
      exact (h_intro_var_42 E₁ g X.ι).1 (fun k => algebraMap X.K K₁ (X.w k)) _ h_coset_eq
        ⟨(W l).coeff k, 1, (hW l).2 k, pred_holds_for_one g, by simp, by simp⟩
    · rw [eval_product_eq]
      exact h_alg_extension_eq l
  have h_algebra_map_eq : Algebra.IsAlgebraic X.K K₁ := by
    have h1 := IntermediateField.isAlgebraic_adjoin (K := X.K) (S := Set.range x') (by
      rintro _ ⟨l, rfl⟩
      exact (h_is_algebraic_4 l).isIntegral)
    refine ⟨fun a => ?_⟩
    have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_iff.1 (h1.isAlgebraic ⟨a, ha⟩)
  let T₁ : Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.T
  have hb₀ : IsTranscendenceBasis X.κ T₁ := X.basis.algebraMap_comp
  let κ₁ : IntermediateField ℚ K₁ := X.κ.map (algebraMap X.K K₁).toRatAlgHom
  have hκ₁ : ∀ y ∈ X.κ, algebraMap X.K K₁ y ∈ κ₁ := fun y hy => ⟨y, hy, rfl⟩
  let φ : X.κ →+* κ₁ :=
    ((algebraMap X.K K₁).comp (algebraMap X.κ X.K)).codRestrict κ₁ fun y => hκ₁ y y.2
  let : Algebra X.κ κ₁ := φ.toAlgebra
  have : IsScalarTower X.κ κ₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul X.κ κ₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.injective
  have : Algebra.IsIntegral X.κ κ₁ := by
    refine ⟨fun w => ?_⟩
    obtain ⟨y, hy, hyw⟩ := w.2
    have : φ ⟨y, hy⟩ = w := Subtype.ext hyw
    rw [← this]
    exact isIntegral_algebraMap
  have hb₁ : IsTranscendenceBasis κ₁ T₁ := (Algebra.IsIntegral.isTranscendenceBasis_iff X.κ κ₁).1 hb₀
  obtain ⟨D, h_etale_chart, h_norm_bound_5⟩ := dual K₁ κ₁ X.s T₁ hb₁
  have group_morphism_eq_of_hom_eq : ∀ a y, D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y) := by
    intro a
    have h0 := ext X.K X.κ K₁ (Fin X.s) X.T X.basis
      ((D a).compAlgebraMap X.K - (Algebra.linearMap X.K K₁).compDer (X.D a)) (fun y hy => by
        simp [X.vertical a y hy, h_etale_chart a _ (hκ₁ y hy)]) fun b => by
        have := h_norm_bound_5 a b
        simp only [T₁, Function.comp_apply] at this
        simp [this, X.dual, apply_ite (algebraMap X.K K₁)]
    intro y
    have := congrArg (fun d : Derivation ℚ X.K K₁ => d y) h0
    simpa [sub_eq_zero] using this
  let 𝒯 : tower_data_probabilistic_independence_bounds X.K K₁ X.s :=
    { κ := X.κ, T := X.T, basis := X.basis, instance_construction_discriminant_height_main := h_algebra_map_eq, D := D,
      vertical := fun a y hy => h_etale_chart a _ (hκ₁ y hy), dual := h_norm_bound_5 }
  have hgen : ∀ e ≥ g, has_small_degree_annihilator (G' e) (X.z.val ∘ X.y) ∨ exponent_bound_membership e (algebraMap X.K K₁ ∘ X.y) z := by
    intro e he
    refine or_iff_not_imp_left.2 fun kernel_nonzero f₁ hf₁ => ?_
    let ω : (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) → K₁ :=
      Sum.elim (Sum.elim (fun k => algebraMap X.K K₁ (X.c k)) fun k => algebraMap X.K K₁ (X.w k))
        (Sum.elim (fun i => algebraMap X.K K₁ (X.T i)) x')
    let bounded_degree_condition_witness_weighted_valuation : Fin X.m ⊕ Fin X.s → (X.γ ⊕ X.ι) ⊕ (Fin X.s ⊕ μ) :=
      Sum.elim (fun k => .inl (.inl (X.j k))) fun i => .inr (.inl i)
    have h_comp_eq_2 : ω ∘ bounded_degree_condition_witness_weighted_valuation = E₁.y := by
      funext i
      rcases i with k | i <;> rfl
    have h_omega_in_za : ∀ i, ω i ∈ z.A := by
      rintro ((k | k) | (i | l))
      exacts [(algebra_map_mem _ (hermitian_matrix_eq k)).1, (algebra_map_mem _ (h_w_ne_zero k)).1, (algebra_map_mem _ (h_mem_3 i)).1, (hx' l).1]
    have hK : ∀ y : X.K, algebraMap X.K K₁ y ∈ gen ω := by
      intro y
      have hy : y ∈ gen (Sum.elim X.c X.w) := by rw [htop]; exact IntermediateField.mem_top
      have hle : (gen (Sum.elim X.c X.w)).toSubfield ≤ (gen ω).toSubfield.comap (algebraMap X.K K₁) := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨q, rfl⟩ | ⟨k | k, rfl⟩)
        · change algebraMap X.K K₁ (algebraMap ℚ X.K q) ∈ gen ω
          rw [← RingHom.comp_apply, eq_ratCast]
          exact SubfieldClass.ratCast_mem _ q
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inl k), rfl⟩
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inl (.inr k), rfl⟩
      exact hle hy
    have h_gen_omega_top : gen ω = ⊤ := by
      refine eq_top_iff.2 fun a _ => ?_
      have hle : (IntermediateField.adjoin X.K (Set.range x')).toSubfield ≤ (gen ω).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro _ (⟨y, rfl⟩ | ⟨l, rfl⟩)
        · exact hK y
        · exact IntermediateField.subset_adjoin ℚ _ ⟨.inr (.inr l), rfl⟩
      have ha : a ∈ IntermediateField.adjoin X.K (Set.range x') := by rw [hadj]; exact IntermediateField.mem_top
      exact hle ha
    have hL : g ≤ G (G e) := he.trans ((growth_function_lower_bound_b hG e).trans (growth_function_lower_bound_b hG _))
    have weighted_monomial_function : E₁.good_tuple_structure_truncated_gauge_approximation (G (G e)) ω := by
      refine ⟨witness_4.trans hL, ?_, ?_⟩
      · simp only [Fintype.card_sum]
        have h1 := g_lower_bound_double hG e
        have h2 := growth_function_lower_bound_b hG (G e)
        simp only [Fintype.card_sum] at hcard
        omega
      · rintro ((k | k) | (i | l))
        · exact approximation_monotone_in_degree_approximation_ring_operations hL (integral_condition_ring_hom_map _ (hcs k))
        · exact approximation_monotone_in_degree_approximation_ring_operations hL (h_coset_eq k)
        · exact approximation_monotone_in_degree_approximation_ring_operations hL (integral_condition_ring_hom_map _ (hTs i))
        · exact approximation_monotone_in_degree_approximation_ring_operations (hG.1 (hG.1 he)) (bounded_dependence l)
    obtain ⟨a, b, -, hb, corollary_Q, hab⟩ := h_extra_param E₁ (G (G e)) _ ω f₁ weighted_monomial_function
      (approximation_monotone_in_degree_approximation_ring_operations ((growth_function_lower_bound_b hG e).trans (growth_function_lower_bound_b hG _)) hf₁) (by rw [h_gen_omega_top]; exact IntermediateField.mem_top)
    obtain ⟨H, hH, h_second_component_10, hspec⟩ := h_valuation_norm E₁ (G (G (G e))) _ ω bounded_degree_condition_witness_weighted_valuation b h_comp_eq_2
      (fun i => approximation_monotone_in_degree_approximation_ring_operations (growth_function_lower_bound_b hG _) (weighted_monomial_function.2.2 i)) hb corollary_Q
    have homogeneous_submodule_as_span : val_in_adjoin ω fun i => z.val (ω i) := fun Q hQ => by
      rw [← (val_respects_aeval z ω h_omega_in_za Q).2, hQ, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
    by_cases hbz : z.val (aeval ω b) = 0
    · exfalso
      apply kernel_nonzero
      have h1 := hspec F (fun i => z.val (ω i)) homogeneous_submodule_as_span (by rw [← (val_respects_aeval z ω h_omega_in_za b).2]; exact hbz)
      have h2 : (fun i => z.val (ω i)) ∘ bounded_degree_condition_witness_weighted_valuation = fun i => Rat.castHom F (X.z.val (X.y i)) := by
        funext i
        rcases i with k | i
        · exact (algebra_map_mem _ (hermitian_matrix_eq _)).2
        · exact (algebra_map_mem _ (h_mem_3 i)).2
      rw [h2, aeval_ring_hom_commute_growth_function_integral_condition] at h1
      refine eval_vanishes_monotone ?_ ⟨H, hH, h_second_component_10, (map_eq_zero_iff _ (Rat.castHom F).injective).1 h1⟩
      exact (iterate_grow_fun_monotone hG (i := 4) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 e)
    · have hinv := hloc _ (val_respects_aeval z ω h_omega_in_za b).1 hbz
      have hf : f₁ = (aeval ω b)⁻¹ * aeval ω a := by
        rw [← hab, ← mul_assoc, inv_mul_cancel₀ corollary_Q, one_mul]
      rw [hf]
      exact mul_mem hinv (val_respects_aeval z ω h_omega_in_za a).1
  refine ⟨K₁, inferInstance, inferInstance, inferInstance, 𝒯, x', z, ⟨rfl, rfl⟩, group_morphism_eq_of_hom_eq, fun l => ⟨?_, (hx' l).2⟩,
    algebra_map_mem, hgen⟩
  exact approximation_monotone_in_degree_approximation_ring_operations ((iterate_grow_fun_monotone hG (i := 2) (j := 99) (by norm_num) le_rfl).trans (hGG'.2 g))
    (bounded_dependence l)

end bounded_height_framework.V.height_bound_framework_2.weighted_family
