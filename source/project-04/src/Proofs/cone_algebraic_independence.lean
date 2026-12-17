import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.dual_derivations_basis
import Proofs.degree_valuation_equiv
import Proofs.integral_adjoin_degree
import Proofs.univariate_mv_eval_bridge

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
private theorem cone_restriction_to_intermediate_field {K F M : Type} [Field K] [Field F] [Field M] [Algebra F M] (z : ring_hom_data K M)
    (E : IntermediateField F M) : ∃ z' : ring_hom_data K E, (∀ y, y ∈ z'.A ↔ y ∈ z.A ∧ z.val y ∈ E) ∧
      ∀ y ∈ z'.A, ((z'.val y : E) : M) = z.val y := by
  classical
  let B : Subring z.A := (E.toSubalgebra.toSubring).comap z.φ
  let e := B.equivMapOfInjective z.A.subtype Subtype.val_injective
  let h_mem_adj : B →+* E := (z.φ.comp B.subtype).codRestrict E (fun b => Subring.mem_comap.mp b.2)
  have complex_sign_to_zmod2 : ∀ {y : K} (hy : y ∈ z.A), z.val y = z.φ ⟨y, hy⟩ := fun hy => by simp [ring_hom_data.val, hy]
  refine ⟨⟨B.map z.A.subtype, h_mem_adj.comp e.symm.toRingHom⟩, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      show z.val (b : K) ∈ E
      rw [complex_sign_to_zmod2 b.2]
      simpa [B] using hb
    · rintro ⟨hy, h_y_witness_2⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [complex_sign_to_zmod2 hy] at h_y_witness_2
      exact h_y_witness_2
  · intro y hy
    have hyA : y ∈ z.A := by
      obtain ⟨b, -, rfl⟩ := hy
      exact b.2
    have hb : ((e.symm ⟨y, hy⟩ : B) : z.A) = ⟨y, hyA⟩ := by
      apply Subtype.ext
      have := Subring.coe_equivMapOfInjective_apply B z.A.subtype Subtype.val_injective (e.symm ⟨y, hy⟩)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    have h1 : (⟨B.map z.A.subtype, h_mem_adj.comp e.symm.toRingHom⟩ : ring_hom_data K E).val y = h_mem_adj (e.symm ⟨y, hy⟩) := by
      simp [ring_hom_data.val, hy]
    rw [h1, complex_sign_to_zmod2 hyA]
    show z.φ ((e.symm ⟨y, hy⟩ : B) : z.A) = z.φ ⟨y, hyA⟩
    rw [hb]

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent a P) (hab : a ≤ b) :
    main_estimates_and_descent b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem eval_vanishes_monotone {σ R : Type} [CommRing R] {a b : ℕ} {t : σ → R} (h : bounded_algebraic_dependence a t)
    (hab : a ≤ b) : bounded_algebraic_dependence b t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding hb hab, hz⟩

private theorem evaluation_divisibility_monotone {ι R : Type} [CommRing R] {a b : ℕ} {y : ι → R} {x : R} (h : bounded_dependence_with_constant a y x)
    (hab : a ≤ b) : bounded_dependence_with_constant b y x :=
  eval_vanishes_monotone h hab

private theorem aeval_ring_hom_commute_cone_fundamental_theory_3 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : σ → R)
    (P : MvPolynomial σ ℤ) : aeval (f ∘ x) P = f (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_subring_membership_cone_fundamental_theory {σ R : Type} [CommRing R] (A : Subring R) (x : σ → R) (hx : ∀ i, x i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval x P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem A a]
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact A.mul_mem hp (hx i)

private theorem weight_extension_injective {σ F M : Type} [Field F] [Field M] {a : ℕ} {t : σ → F}
    (f : F →+* M) (h : bounded_algebraic_dependence a (f ∘ t)) : bounded_algebraic_dependence a t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨H, h0, hb, f.injective ?_⟩
  rw [← aeval_ring_hom_commute_cone_fundamental_theory_3, hz, map_zero]

private theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le (fun x => monotone_growth_bound hG x) k b : b ≤ G^[k] b)

private theorem val_zero_cone_fundamental_theory {K M : Type} [Field K] [Field M] (z : ring_hom_data K M) : z.val 0 = 0 := by
  simp only [ring_hom_data.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ


theorem cone_galois_lift_main : cone_galois_lift_property := by
  intro hD hE h_prime_ideal_2 G G' hL hS hC hV s e n F _ _ t hns orthogonal_bracket_yields_scalar hex
  have hG := hL.1
  have fiber_product_construction : ∀ b, b ≤ G b := monotone_growth_bound hG
  have tower_growth_result : ∀ b, b ≤ G' b := fun b =>
    (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 99) b).trans (hL.2 b)
  have h2_applied : G (G e) ≤ G' e := (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 2 ≤ 99) e).trans (hL.2 e)
  have h2s : G (G s) ≤ G' s := (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 2 ≤ 99) s).trans (hL.2 s)
  have h_g_le : G s ≤ G e := hG.1 orthogonal_bracket_yields_scalar
  set e' := max e (G s) with coroot_commutes_with_other_e
  have e_le_ge : e' ≤ G e := max_le (fiber_product_construction e) h_g_le
  have h_g_le_g' : G e' ≤ G' e := (hG.1 e_le_ge).trans h2_applied
  have hee' : e ≤ e' := le_max_left _ _
  have h_s_le_max : G s ≤ e' := le_max_right _ _
  have hs1 : 1 ≤ s := by omega
  have wronskian_valuation_bounds_2 : G 1 ≤ e' := (hG.1 hs1).trans h_s_le_max
  have h_scalar_bound : s ≤ e' := orthogonal_bracket_yields_scalar.trans hee'
  obtain ⟨K, _, _, τ, hτ, hfg, r, w, hr, hw, denominator_ne_zero_x, hgen, hlift⟩ := univariate_evaluation_and_ring_homomorphisms.transcendence_basis_finite_generation G hC s n hns.le
  obtain ⟨is_special_valuation_point, h_dual_derivations⟩ := dual_derivations_existence.exists_basis_dual_to_transcendence_basis hD hE τ hτ
  let X : transcendence_cone_data n := ⟨K, τ, is_special_valuation_point, hτ, h_dual_derivations, hfg⟩
  let Ω := AlgebraicClosure F
  let t' : Fin n → Ω := algebraMap F Ω ∘ t
  have h_weighted_result : ∀ a ≤ G' e, ¬ bounded_algebraic_dependence a t' := fun a ha h =>
    hex (eval_vanishes_monotone (weight_extension_injective (algebraMap F Ω) h) ha)
  obtain ⟨z', h_nonvanish, h_cond⟩ := h_prime_ideal_2 n K Ω τ t' hτ.1
  have symplectic_faithful : ∀ a ≤ G' e, ∀ f, bounded_dependence_with_constant a τ f → f ∈ z'.A := fun a ha f hf => h_cond a (h_weighted_result a ha) f hf
  have h0 : bounded_dependence_with_constant 1 τ (0 : K) := by
    refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
    simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
  have h_tendsto_10 : ∀ l, bounded_dependence_with_constant (G 1) τ (τ l) :=
    (hS.1 { K := K, τ := Fin n, y := τ, indep := hτ.1 } 1 0 0 h0 h0).2.2.2.2.1
  obtain ⟨-, -, h_finite_dim_sub⟩ := hV e' n X Ω z' (hns.le.trans h_scalar_bound) (fun f hf => symplectic_faithful _ h_g_le_g' f hf)
  have z_comp_tau_eq : z'.val ∘ τ = t' := funext fun l => (h_nonvanish l).2
  have complex_sign_to_zmod2 : ∀ P : MvPolynomial (Fin n) ℤ, z'.val (aeval τ P) = aeval t' P := fun P => by
    rw [((h_finite_dim_sub (Fin n) τ fun l => evaluation_divisibility_monotone (h_tendsto_10 l) wronskian_valuation_bounds_2).1 P).1]
    exact congrArg (fun u => aeval u P) z_comp_tau_eq
  have hle : s ≤ G' e := orthogonal_bracket_yields_scalar.trans (tower_growth_result e)
  have h_nonzero_points_sum : ∀ x : Ω, bounded_dependence_with_constant s t' x → ∃ a, bounded_dependence_with_constant s τ a ∧ z'.val a = x :=
    option_equiv_degree_valuation.lift_through τ z' s t' hlift (fun f hf => symplectic_faithful s hle f hf) complex_sign_to_zmod2 (h_weighted_result s hle)
  let z_image_set : Set Ω := Set.range (fun i => z'.val (w i))
  have h_val_ext : ∀ i, bounded_dependence_with_constant s t' (z'.val (w i)) := by
    intro i
    obtain ⟨H, h_alg_indep_apply, hb, hz⟩ := hw i
    refine ⟨H, h_alg_indep_apply, hb, ?_⟩
    have weighted_monomial_function : ∀ o : Option (Fin n), bounded_dependence_with_constant e' X.τ (o.elim (w i) τ) := by
      intro o
      cases o with
      | none => exact evaluation_divisibility_monotone (hw i) h_scalar_bound
      | some l => exact evaluation_divisibility_monotone (h_tendsto_10 l) wronskian_valuation_bounds_2
    have key := ((h_finite_dim_sub (Option (Fin n)) (fun o => o.elim (w i) τ) weighted_monomial_function).1 H).1
    have h_sum_elim_eq : (fun o : Option (Fin n) => o.elim (z'.val (w i)) t') = z'.val ∘ fun o => o.elim (w i) τ := by
      funext o
      cases o with
      | none => rfl
      | some l => exact (h_nonvanish l).2.symm
    rw [h_sum_elim_eq, ← key]
    change z'.val (aeval (fun o : Option (Fin n) => o.elim (w i) τ) H) = 0
    rw [hz, val_zero_cone_fundamental_theory]
  have bounded_integral_power_and_root : ∀ v ∈ z_image_set, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ z_image_set := by
    rintro v ⟨i, rfl⟩
    obtain ⟨q, zero_character_bounded_denominator, h_fourth_component_2, hqv, hq_mem⟩ :=
      option_equiv_degree_valuation.minimal_polynomial_existence_option_equiv_degree_valuation t (fun h => hex (eval_vanishes_monotone h hle)) _ (h_val_ext i)
    refine ⟨q, zero_character_bounded_denominator, h_fourth_component_2, hqv, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := h_nonzero_points_sum y (hq_mem y hy)
    obtain ⟨j, rfl⟩ := denominator_ne_zero_x a ha
    exact ⟨j, rfl⟩
  obtain ⟨h_finite_dim_2, l_prime_exists, total_coeff_degree⟩ := adjoin_degree_bounds.finite_galois_adjoin_degree_bound z_image_set (Set.finite_range _) s bounded_integral_power_and_root
  set E := IntermediateField.adjoin F z_image_set with h_e_def_2
  have := h_finite_dim_2
  have hNF : NumberField E :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F E }
  obtain ⟨z, hmem, quotient_mk_2⟩ := cone_restriction_to_intermediate_field z' E
  have h_forall_i_4 : ∀ f, bounded_dependence_with_constant e' τ f → z'.val f ∈ E := by
    intro f hf
    have hc := (h_finite_dim_sub (Fin r) w (fun i => evaluation_divisibility_monotone (hw i) h_scalar_bound)).2 (by simpa using hr.trans h_s_le_max) f
      (by rw [hgen]; trivial) hf
    have hsub : Subfield.closure (Set.range (z'.val ∘ w)) ≤ E.toSubfield :=
      Subfield.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F z_image_set ⟨i, rfl⟩)
    exact hsub hc
  have bounded_dep_in_set : ∀ f, bounded_dependence_with_constant e τ f → f ∈ z.A := fun f hf =>
    (hmem f).2 ⟨symplectic_faithful e (tower_growth_result e) f hf, h_forall_i_4 f (evaluation_divisibility_monotone hf hee')⟩
  have h_result_5 : ∀ l, τ l ∈ z.A := fun l =>
    (hmem _).2 ⟨(h_nonvanish l).1, by rw [(h_nonvanish l).2]; exact E.algebraMap_mem (t l)⟩
  have e_le_tau_pow : z.val ∘ τ = algebraMap F E ∘ t :=
    funext fun l => Subtype.ext (by rw [Function.comp_apply, quotient_mk_2 _ (h_result_5 l), (h_nonvanish l).2]; rfl)
  have aeval_compat : ∀ P : MvPolynomial (Fin n) ℤ, aeval t' P = algebraMap F Ω (aeval t P) := fun P =>
    aeval_ring_hom_commute_cone_fundamental_theory_3 (algebraMap F Ω) t P
  have h_aeval_in_z : ∀ P : MvPolynomial (Fin n) ℤ, aeval τ P ∈ z.A := fun P =>
    (hmem _).2 ⟨aeval_subring_membership_cone_fundamental_theory z'.A τ (fun l => (h_nonvanish l).1) P,
      by rw [complex_sign_to_zmod2, aeval_compat]; exact E.algebraMap_mem _⟩
  have h_uniform_inducing : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = algebraMap F E (aeval t P) := fun P =>
    Subtype.ext (by rw [quotient_mk_2 _ (h_aeval_in_z P), complex_sign_to_zmod2, aeval_compat]; rfl)
  have h_forall_q_2 : z_image_set.ncard ≤ r := by
    have := Set.ncard_image_le (s := (Set.univ : Set (Fin r))) (f := fun i => z'.val (w i)) (Set.toFinite _)
    rwa [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have h_deg_le_e : finrank F E ≤ G' s := by
    calc finrank F E ≤ s ^ z_image_set.ncard := total_coeff_degree
      _ ≤ s ^ r := Nat.pow_le_pow_right hs1 h_forall_q_2
      _ ≤ s ^ G s := Nat.pow_le_pow_right hs1 hr
      _ ≤ (G s + 2) ^ (G s + 2) :=
        (Nat.pow_le_pow_left (by linarith [fiber_product_construction s]) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G s) := hG.2 (G s)
      _ ≤ G' s := h2s
  have h_w_ne_zero : ∀ i, w i ∈ z.A := fun i => bounded_dep_in_set _ (evaluation_divisibility_monotone (hw i) orthogonal_bracket_yields_scalar)
  have himage : E.val '' Set.range (z.val ∘ w) = z_image_set := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (quotient_mk_2 _ (h_w_ne_zero i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, quotient_mk_2 _ (h_w_ne_zero i)⟩
  have over_field : X.Over z F (G' s) := by
    refine ⟨hns.le.trans (tower_growth_result s), fun l => ⟨t l, ?_⟩, r, w,
      ⟨hr.trans ((fiber_product_construction (G s)).trans h2s), fun i => evaluation_divisibility_monotone (hw i) (tower_growth_result s)⟩, hgen, ?_⟩
    · exact (congrFun e_le_tau_pow l).symm
    · apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val, himage]
  have h_domination_data : X.schanuel_constants z.val s := by
    intro L _ ρ x hx
    let ultrametric_data_def : ring_hom_data K L := ⟨z.A, ρ.comp z.φ⟩
    have hzρ : ∀ y, ultrametric_data_def.val y = ρ (z.val y) := by
      intro y
      by_cases hy : y ∈ z.A
      · simp [ring_hom_data.val, hy, ultrametric_data_def]
      · simp [ring_hom_data.val, hy, ultrametric_data_def]
    have algebra_map_eq : ρ ∘ z.val ∘ τ = (ρ.comp (algebraMap F E)) ∘ t := by
      rw [e_le_tau_pow]
      rfl
    obtain ⟨a, ha, hax⟩ := option_equiv_degree_valuation.lift_through τ ultrametric_data_def s (ρ ∘ z.val ∘ τ) hlift
      (fun f hf => bounded_dep_in_set f (evaluation_divisibility_monotone hf orthogonal_bracket_yields_scalar))
      (fun P => by rw [hzρ, h_uniform_inducing, algebra_map_eq, aeval_ring_hom_commute_cone_fundamental_theory_3]; rfl)
      (by rw [algebra_map_eq]; exact fun h => hex (eval_vanishes_monotone (weight_extension_injective _ h) hle)) x hx
    exact ⟨a, ha, by rw [← hzρ]; exact hax⟩
  exact ⟨X, E, inferInstance, hNF, inferInstance, z, l_prime_exists, h_deg_le_e, over_field, bounded_dep_in_set, e_le_tau_pow,
    fun L _ ρ x hx => hlift L ρ x hx, h_domination_data⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
