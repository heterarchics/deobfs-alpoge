module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.weighted_homogeneous_decomp_2
import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation bounded_height_framework.graded_localization_algebra bounded_height_framework.ring_localization_derivation bounded_height_framework.gaussian_theta_transformations Fintype
open scoped Nat

variable {g M : ℕ}

private theorem smooth_algebra_transfer {A₁ A₂ B₁ B₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e : A₁ ≃+* A₂) (f : B₁ ≃+* B₂)
    (hf : ∀ a, f (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (e a)) [Algebra.Smooth A₁ B₁] :
    Algebra.Smooth A₂ B₂ := by
  let _ : Algebra A₂ A₁ := e.symm.toRingHom.toAlgebra
  let _ : Algebra A₂ B₁ := ((algebraMap A₁ B₁).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower A₂ A₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e' : A₂ ≃ₐ[A₂] A₁ := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Algebra.Smooth A₂ A₁ :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv e'
      finitePresentation := Algebra.FinitePresentation.equiv e' }
  have : Algebra.Smooth A₂ B₁ := Algebra.Smooth.comp A₂ A₁ B₁
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := f) fun a => by
    change f (algebraMap A₁ B₁ (e.symm a)) = _
    rw [hf, RingEquiv.apply_symm_apply])

private theorem smooth_adjoin_transfer {K A₁ A₂ : Type} [Field K] [CommRing A₁] [CommRing A₂] [Algebra A₁ K]
    [Algebra A₂ K] (h₁ : Function.Injective (algebraMap A₁ K)) (h₂ : Function.Injective (algebraMap A₂ K))
    (hr : ∀ x : K, (∃ a, algebraMap A₁ K a = x) ↔ ∃ b, algebraMap A₂ K b = x) (S : Set K)
    (hs : Algebra.Smooth A₁ (Algebra.adjoin A₁ S)) : Algebra.Smooth A₂ (Algebra.adjoin A₂ S) := by
  choose toB h_to_b using fun a : A₁ => (hr (algebraMap A₁ K a)).1 ⟨a, rfl⟩
  choose toA to_a_map using fun b : A₂ => (hr (algebraMap A₂ K b)).2 ⟨b, rfl⟩
  let e : A₁ ≃+* A₂ :=
    { toFun := toB
      invFun := toA
      left_inv := fun a => h₁ (by rw [to_a_map, h_to_b])
      right_inv := fun b => h₂ (by rw [h_to_b, to_a_map])
      map_mul' := fun a b => h₂ (by rw [h_to_b, map_mul, map_mul, h_to_b, h_to_b])
      map_add' := fun a b => h₂ (by rw [h_to_b, map_add, map_add, h_to_b, h_to_b]) }
  have hR : Set.range (algebraMap A₁ K) = Set.range (algebraMap A₂ K) := Set.ext fun y => hr y
  have hS : ∀ x : K, x ∈ Algebra.adjoin A₁ S ↔ x ∈ Algebra.adjoin A₂ S := fun x => by
    rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hR]
  let f : Algebra.adjoin A₁ S ≃+* Algebra.adjoin A₂ S :=
    { toFun := fun x => ⟨x, (hS x).1 x.2⟩
      invFun := fun x => ⟨x, (hS x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact smooth_algebra_transfer e f fun a => Subtype.ext (h_to_b a).symm

private theorem aeval_in_subring_closure_simultaneous_vanishing_lift {σ K : Type} [CommRing K] (v : σ → K) (F : MvPolynomial σ ℤ) :
    aeval v F ∈ Subring.closure (Set.range v) := by
  induction F using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure ⟨i, rfl⟩)

private theorem rho_eval_commutes_with_map (T : ConeData g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    fraction_ring_lift_to_target g (T.ρ F) = aeval (fun l => fraction_ring_lift_to_target g (T.ρ (X l))) F := by
  have h : (fraction_ring_lift_to_target g).comp T.ρ =
      (aeval fun l => fraction_ring_lift_to_target g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] complex_extension_type g).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (((fraction_ring_lift_to_target g).comp T.ρ).comp C)
      ((aeval fun l => fraction_ring_lift_to_target g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] complex_extension_type g).toRingHom.comp C)) n)
      (fun l => (aeval_X (fun l => fraction_ring_lift_to_target g (T.ρ (X l))) l).symm)
  exact RingHom.congr_fun h F

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds _ (Option τ) a b H H).1 h hb, he⟩

theorem iterated_factorial_divisibility_result {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hA : group_hypotheses_conjunction G) {s : ℕ} {T : ConeData g M} (hL : valid_params_simultaneous_vanishing_lift g M)
    (hs : cone_structure_simultaneous_vanishing_lift T s) {N : ℕ} (valuation_bound_submodule_2 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r) :
    smooth_at_all_points (T.localization_away_type N k) (algebra_map_coefficient (g := g) M) := by
  classical
  obtain ⟨-, hM, h4, -, ht, -⟩ := hL
  have h2 : 2 ∣ M := (by norm_num : (2 : ℕ) ∣ 4).trans h4
  obtain ⟨⟨intro_hypothesis_2, -⟩, -, ha_witness_3⟩ := hA
  have h_intro_var_52 : size_bound_class.number_field_p_adic_transfer G := intro_hypothesis_2.2.1
  have hSA : smoothness_transfer_bounded_integral_presentation G := ha_witness_3.2.2.2.1
  have h_q_2 : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have fiber_product_construction : id ≤ G := fun b => (Nat.le_add_right b 2).trans (h_q_2 b)
  have is_match_at : Monotone fun n => G^[n] s := fun i j hij => Function.monotone_iterate_of_id_le fiber_product_construction hij s
  have hs1 : 1 ≤ s := by have := hs.level; omega
  have h_g_le_iterate_2 : G s ≤ G^[10] s := is_match_at (by norm_num : 1 ≤ 10)
  have term_juztjx : G (G s) ≤ G^[10] s := is_match_at (by norm_num : 2 ≤ 10)
  have hfac : (s + 2)! ∣ N := (Nat.factorial_dvd_factorial ((h_q_2 s).trans h_g_le_iterate_2)).trans hN
  have h_divisibility_4 : 2 * T.N₀ ∣ N := by
    have h1 : s ! * 2 ∣ (s + 2)! := Nat.factorial_mul_factorial_dvd_factorial_add s 2
    have h3 : T.N₀ * 2 ∣ s ! * 2 := mul_dvd_mul_right hs.lattice_bounds_conjunction.2.2.2.2 2
    rw [mul_comm]
    exact h3.trans (h1.trans hfac)
  have h_factorial_dvd_n : (G (G s))! ∣ N := (Nat.factorial_dvd_factorial term_juztjx).trans hN
  obtain ⟨τ, _, y, hy, weighted_monomial_function⟩ := hs.sized
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy
  have h_gauge_approx_4 : E.good_tuple_structure_truncated_gauge_approximation s (cone_target_map T) := weighted_monomial_function
  have hN' : (N : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 valuation_bound_submodule_2.ne'
  have h_embed_exists : fraction_ring_lift_to_target g (T.ρ (T.ch k)) ≠ 0 := T.ch_image_nonzero k
  have h_chi_4 : algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.ch k)) = fraction_ring_lift_to_target g (T.ρ (T.ch k)) :=
    rfl
  have h_aeval_zero_12 := rho_eval_commutes_with_map T
  have hx : ∀ l, bounded_dependence_with_constant s E.y (fraction_ring_lift_to_target g (T.ρ (X l))) := fun l => h_gauge_approx_4.2.2 (.inl l)
  have hB1 : main_estimates_and_descent s (1 : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) := by
    simpa using (bounded_poly_closure_properties_holds _ (T.cone.θ ⊕ T.cone.η) s s 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hBX : ∀ (σ : Type) (i : σ), main_estimates_and_descent s (X i : MvPolynomial σ ℤ) := fun σ i =>
    (bounded_poly_closure_properties_holds σ σ 1 s (X i) 0).1 hs1 ((bounded_poly_closure_properties_holds σ σ 1 s 0 0).2.2.1 i)
  let w : Option (T.cone.θ ⊕ T.cone.η) → complex_extension_type g :=
    fun o => o.elim (fraction_ring_lift_to_target g (T.ρ (T.ch k)))⁻¹ fun l => fraction_ring_lift_to_target g (T.ρ (X l))
  have h_witness_63 : ∀ o, bounded_dependence_with_constant (G s) E.y (w o) := by
    rintro (_ | l)
    · refine (h_intro_var_52 E s (T.cone.θ ⊕ T.cone.η)).1 _ _ hx ⟨1, T.ch k, hB1, hs.triple_from_pair.2.2.1 k, ?_, ?_⟩
      · rw [← h_aeval_zero_12]; exact h_embed_exists
      · rw [← h_aeval_zero_12, map_one]; exact mul_inv_cancel₀ h_embed_exists
    · exact approx_bound_monotone_degree (fiber_product_construction s) (hx l)
  have h_aeval_eq_map : E.good_tuple_structure_truncated_gauge_approximation (G s) w := by
    refine ⟨h_gauge_approx_4.1.trans (fiber_product_construction s), ?_, h_witness_63⟩
    have hc := h_gauge_approx_4.2.1
    have := h_q_2 s
    simp only [Fintype.card_option, Fintype.card_sum] at hc ⊢
    omega
  have hI : ∀ t : complex_extension_type g, t ∈ adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair N k) ↔ t ∈ ring_closure_with_inverse N w := by
    intro t
    constructor
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        rw [Set.mem_singleton_iff] at hu
        subst hu
        rw [T.scaled_generator_alg_map, mul_inv]
        exact mul_mem (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨none, rfl⟩))
      | algebraMap r =>
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
        change fraction_ring_lift_to_target g (T.ρ F) ∈ _
        rw [h_aeval_zero_12]
        refine Subring.closure_mono ?_ (aeval_in_subring_closure_simultaneous_vanishing_lift _ F)
        rintro u ⟨l, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨some l, rfl⟩
      | add u v _ _ hu boolean_component_weight => exact add_mem hu boolean_component_weight
      | mul u v _ _ hu boolean_component_weight => exact mul_mem hu boolean_component_weight
    · intro ht
      refine (Subring.closure_le (t := (adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair N k)).toSubring)).2 ?_ ht
      rintro u (rfl | ⟨o, rfl⟩)
      · have e : (N : complex_extension_type g)⁻¹ = algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.quotient_mk (T.ch k)) *
            (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.mk_n_pair N k))⁻¹ := by
          rw [T.scaled_generator_alg_map, h_chi_4]
          field_simp
        change (N : complex_extension_type g)⁻¹ ∈ adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair N k)
        rw [e]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rcases o with _ | l
        · have e : (fraction_ring_lift_to_target g (T.ρ (T.ch k)))⁻¹ = (N : complex_extension_type g) *
              (algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.mk_n_pair N k))⁻¹ := by
            rw [T.scaled_generator_alg_map, h_chi_4]
            field_simp
          change (fraction_ring_lift_to_target g (T.ρ (T.ch k)))⁻¹ ∈ adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair N k)
          rw [e]
          exact mul_mem (natCast_mem _ N) (Algebra.subset_adjoin rfl)
        · exact Subalgebra.algebraMap_mem _ (T.cone.quotient_mk (X l))
  have hsub : ∀ t, t ∈ ring_closure_with_inverse N w → t ∈ adjoin_range_bounded_integral_presentation w := fun t ht => by
    refine (Subring.closure_le (t := (adjoin_range_bounded_integral_presentation w).toSubring)).2 ?_ ht
    rintro u (rfl | ⟨o, rfl⟩)
    · have e : (N : complex_extension_type g)⁻¹ = algebraMap ℚ (complex_extension_type g) (N : ℚ)⁻¹ := by simp
      change (N : complex_extension_type g)⁻¹ ∈ adjoin_range_bounded_integral_presentation w
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin ⟨o, rfl⟩
  have complex_structure_sq : ∀ t : complex_extension_type g, t ∈ fraction_subalgebra_graded_localization_algebra (T.localization_away_type N k) (complex_extension_type g) ↔ t ∈ adjoin_range_bounded_integral_presentation w := by
    intro t
    constructor
    · intro ht
      obtain ⟨n, b, hn, hb⟩ := (mem_fraction_subalgebra_iff _ _).1 ht
      have hb' : (b : complex_extension_type g) ∈ adjoin_range_bounded_integral_presentation w := hsub _ ((hI _).1 b.2)
      have hn' : (n : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have e : t = algebraMap ℚ (complex_extension_type g) (n : ℚ)⁻¹ * (b : complex_extension_type g) := by
        rw [map_inv₀, map_natCast]
        change t = (n : complex_extension_type g)⁻¹ * algebraMap (T.localization_away_type N k) (complex_extension_type g) b
        rw [← hb]
        field_simp
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hb'
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨o, rfl⟩ := hu
        exact Subalgebra.algebraMap_mem (fraction_subalgebra_graded_localization_algebra (T.localization_away_type N k) (complex_extension_type g))
          (⟨w o, (hI _).2 (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨o, rfl⟩))⟩ : T.localization_away_type N k)
      | algebraMap q =>
        refine (mem_fraction_subalgebra_iff _ _).2 ⟨q.den, (q.num : T.localization_away_type N k), q.den_pos, ?_⟩
        rw [map_intCast, eq_ratCast, Rat.cast_def]
        have hd : (q.den : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        field_simp
      | add u v _ _ hu boolean_component_weight => exact add_mem hu boolean_component_weight
      | mul u v _ _ hu boolean_component_weight => exact mul_mem hu boolean_component_weight
  obtain ⟨algebraically_closed_height_comparison⟩ := T.nonempty_quadratic_module valuation_bound_submodule_2 h_divisibility_4 k
  obtain ⟨P, hP, -⟩ := algebraically_closed_height_comparison.exists_polynomial_with_preserved_data hM h2
  intro c
  have hc0 : algebra_map_coefficient (g := g) M c ≠ 0 := algebra_map_coefficient_nonzero M c
  let z : derivation_rank_kernel_structure g M → complex_extension_type g := fun a => algebra_map_coefficient (g := g) M a / algebra_map_coefficient M c
  have h_factorization_3 : E.good_tuple_structure_truncated_gauge_approximation (G s) z := by
    refine ⟨h_gauge_approx_4.1.trans (fiber_product_construction s), ?_, fun a => ?_⟩
    · have hc := h_gauge_approx_4.2.1
      have := h_q_2 s
      simp only [Fintype.card_sum] at hc
      omega
    · refine (h_intro_var_52 E s (derivation_rank_kernel_structure g M)).1 (algebra_map_coefficient M) _ (fun a => h_gauge_approx_4.2.2 (.inr a))
        ⟨X a, X c, hBX _ a, hBX _ c, ?_, ?_⟩
      · rw [aeval_X]; exact hc0
      · rw [aeval_X, aeval_X]
        change algebra_map_coefficient M c * (algebra_map_coefficient M a / algebra_map_coefficient M c) = _
        field_simp
  have hQ := (T.tower_deriv_implies_approximation hM h2 ht valuation_bound_submodule_2 h_divisibility_4 k P hP).1 c
  have hQ' : Algebra.Smooth (adjoin_range_bounded_integral_presentation w) (Algebra.adjoin (adjoin_range_bounded_integral_presentation w) (Set.range z)) :=
    smooth_adjoin_transfer Subtype.val_injective Subtype.val_injective
      (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (complex_structure_sq u).1 (ha ▸ a.2)⟩, rfl⟩,
        fun ⟨a, ha⟩ => ⟨⟨u, (complex_structure_sq u).2 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hQ
  have morphism_evaluation_at_points := hSA E (G s) _ _ w z h_aeval_eq_map h_factorization_3 hQ'.formallySmooth N valuation_bound_submodule_2.ne' h_factorial_dvd_n
  exact smooth_adjoin_transfer Subtype.val_injective Subtype.val_injective
    (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hI u).2 (ha ▸ a.2)⟩, rfl⟩,
      fun ⟨a, ha⟩ => ⟨⟨u, (hI u).1 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) morphism_evaluation_at_points

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
