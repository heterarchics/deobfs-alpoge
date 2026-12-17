import Mathlib
import Proofs.galois_endomorphism_iterates
import Proofs.galois_invariant_base_field
import Proofs.galois_cohomology_norm

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences

private lemma tensor_action_one {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (u : (F ⊗[K] M)ˣ) : units_map_tensor_equiv K M F 1 u = u :=
  Units.ext (by change multiplicative_action_instance K M F 1 (u : F ⊗[K] M) = u; exact gl_rep_one _)

private lemma tensor_action_power_iterate {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (x : Additive (F ⊗[K] M)ˣ) :
    ((comm_group_hom_to_additive_end (units_map_tensor_equiv K M F σ)) ^ i) x = Additive.ofMul (units_map_tensor_equiv K M F (σ ^ i) x.toMul) := by
  induction i generalizing x with
  | zero => rw [pow_zero, pow_zero, tensor_action_one]; rfl
  | succ i ih =>
    rw [pow_succ' (comm_group_hom_to_additive_end (units_map_tensor_equiv K M F σ)) i, pow_succ' σ i, unit_tensor_action_mul]
    change (comm_group_hom_to_additive_end (units_map_tensor_equiv K M F σ)) (((comm_group_hom_to_additive_end (units_map_tensor_equiv K M F σ)) ^ i) x) = _
    rw [ih]
    rfl

private lemma add_monoid_end_sum_apply {A : Type*} [AddCommGroup A] (f : ℕ → AddMonoid.End A) (n : ℕ)
    (x : A) : (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl

private lemma tensor_action_iterated_product {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (n : ℕ) (u : (F ⊗[K] M)ˣ) :
    sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (units_map_tensor_equiv K M F σ)) n (Additive.ofMul u) =
      Additive.ofMul (∏ i ∈ Finset.range n, units_map_tensor_equiv K M F (σ ^ i) u) := by
  rw [sum_of_iterated_endomorphism, add_monoid_end_sum_apply]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [tensor_action_power_iterate]
  rfl

private lemma norm_product_galois {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] [IsGalois K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), multiplicative_action_instance K M F (σ ^ i) x = p_adic_norm_formula K M F x := by
  classical
  rw [p_adic_norm_formula, ← IsCyclic.image_range_orderOf hσ, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij

private lemma tensor_norm_one {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] : p_adic_norm_formula K M F 1 = 1 := by
  simp only [p_adic_norm_formula, map_one, Finset.prod_const_one]

private lemma tensor_norm_mul {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (x y : F ⊗[K] M) :
    p_adic_norm_formula K M F (x * y) = p_adic_norm_formula K M F x * p_adic_norm_formula K M F y := by
  simp [p_adic_norm_formula, map_mul, Finset.prod_mul_distrib]

private lemma adic_unit_norm_membership {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ) :
    a ∈ adic_unit_subgroup_from_completion K M v ↔ ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
      algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) a =
        p_adic_norm_formula K M (v.adicCompletion K) u := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, by rw [Units.val_one, Units.val_one, map_one, tensor_norm_one]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      exact ⟨u * u', by rw [Units.val_mul, Units.val_mul, map_mul, tensor_norm_mul, hu, hu']⟩
    | inv x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨u⁻¹, ?_⟩
      have h1 : p_adic_norm_formula K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
          algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x = 1 := by
        rw [hu, ← tensor_norm_mul, Units.inv_mul, tensor_norm_one]
      calc algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _)
          = p_adic_norm_formula K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _) := by
            rw [h1, one_mul]
        _ = p_adic_norm_formula K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) := by
            rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · intro ha
    exact Subgroup.subset_closure ha

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem cyclic_group_index_formula (hcyc : IsCyclic Gal(M/K)) :
    (adic_unit_subgroup_from_completion K M v).index = Module.finrank K M / fiber_cardinality_over_ideal K M v.asIdeal := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : Infinite (v.adicCompletion K) := inferInstance
  have bounded_integer_matrix_span : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨-, hH⟩ := adic_galois_determinant_formula (v := v) σ hσ
  have hm1 : Nat.card (quotient_ker_sum_mod_range_one_minus_sigma (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ)) = 1 := by
    change ((1 - comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)).range.addSubgroupOf
      (sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ)).ker).index = 1
    rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
    intro x hx
    have hx' := hx
    change sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ)
      (Additive.ofMul x.toMul) = 0 at hx'
    rw [tensor_action_iterated_product] at hx'
    have H_product_rule : ∏ i ∈ Finset.range (orderOf σ), multiplicative_action_instance K M (v.adicCompletion K) (σ ^ i)
        (x.toMul : v.adicCompletion K ⊗[K] M) = 1 := by
      have := congrArg Units.val (ofMul_eq_zero.mp hx')
      rw [Units.coe_prod] at this
      exact this
    obtain ⟨t, ht⟩ := galois_cohomology_norm_one σ hσ x.toMul H_product_rule
    refine ⟨Additive.ofMul t, ?_⟩
    change Additive.ofMul t - Additive.ofMul (units_map_tensor_equiv K M (v.adicCompletion K) σ t) = x
    rw [← ofMul_div]
    apply Additive.toMul.injective
    change t / units_map_tensor_equiv K M (v.adicCompletion K) σ t = x.toMul
    symm
    rw [eq_div_iff_mul_eq']
    exact Units.ext ht
  have hfix : ∀ c : Additive (v.adicCompletion K)ˣ,
      MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c ∈
        (1 - comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)).ker := by
    intro c
    change MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c - comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)
        (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c) = 0
    rw [sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact (tensor_action_fixes_algebra_map σ _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Additive (v.adicCompletion K)ˣ →+
      (1 - comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)).ker, ∀ c,
      ((π c : Additive (v.adicCompletion K ⊗[K] M)ˣ).toMul : v.adicCompletion K ⊗[K] M) =
        algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) (c.toMul : _) :=
    ⟨AddMonoidHom.codRestrict (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] M)).toMonoidHom)) _ hfix, fun c => rfl⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hx1 : units_map_tensor_equiv K M (v.adicCompletion K) σ x.toMul = x.toMul := by
      have h : x - comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ) x = 0 := hx
      rw [sub_eq_zero] at h
      exact congrArg Additive.toMul h.symm
    have hxa : multiplicative_action_instance K M (v.adicCompletion K) σ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul :=
      congrArg Units.val hx1
    have cubic_diophantine_bound_for_helper_fn : ∀ τ : Gal(M/K),
        multiplicative_action_instance K M (v.adicCompletion K) τ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul := by
      intro τ
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (hσ τ))
      rw [tensor_action_pow]
      exact Function.iterate_fixed hxa k
    obtain ⟨c, hc⟩ := galois_invariant_is_base _ cubic_diophantine_bound_for_helper_fn
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (x.toMul).ne_zero hc
    refine ⟨Additive.ofMul (Units.mk0 c hc0), ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [hπ]
    exact hc.symm
  have hcomap : ((sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)).ker).comap π =
        (adic_unit_subgroup_from_completion K M v).toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change _ ↔ Additive.toMul c ∈ adic_unit_subgroup_from_completion K M v
    rw [adic_unit_norm_membership]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.toMul, ?_⟩
      have hy' : sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ)
          (Additive.ofMul y.toMul) = (π c : Additive (v.adicCompletion K ⊗[K] M)ˣ) := hy
      rw [tensor_action_iterated_product] at hy'
      have h2 := congrArg Units.val (congrArg Additive.toMul hy')
      rw [hπ] at h2
      rw [← norm_product_galois σ hσ, ← h2, toMul_ofMul, Units.coe_prod]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, (tensor_action_iterated_product σ (orderOf σ) u).trans ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      rw [hπ, hu, ← norm_product_galois σ hσ]
      change ((∏ i ∈ Finset.range (orderOf σ), units_map_tensor_equiv K M (v.adicCompletion K) (σ ^ i) u :
        (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) = _
      rw [Units.coe_prod]
      rfl
  have hm0 : Nat.card (quotient_ker_one_minus_sigma_mod_range (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ)) =
      (adic_unit_subgroup_from_completion K M v).index := by
    change ((sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)).ker).index = _
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, Subgroup.index_toAddSubgroup]
  rw [rational_cardinality_ratio, hm1, Nat.cast_one, div_one] at hH
  have h0 : Nat.card (quotient_ker_one_minus_sigma_mod_range (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ)) =
      orderOf σ / fiber_cardinality_over_ideal K M v.asIdeal := by
    exact_mod_cast hH
  rw [← hm0, h0, bounded_integer_matrix_span]

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
