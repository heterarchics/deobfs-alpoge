import Mathlib
import Proofs.galois_filtration_lifting
import Proofs.integral_element_subgroup
import Proofs.adic_approximation
import Proofs.galois_quotient_order
import Proofs.exact_sequence_invariants
import Proofs.neumann_series_quotients

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

open invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences

private theorem galois_normal_element_exists (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] :
    ∃ α : M, LinearIndependent K (fun τ : Gal(M/K) => τ α) ∧ IsIntegral ℤ α := by
  set α₀ := IsGalois.normalBasis K M 1 with hα₀
  have hli : LinearIndependent K (fun τ : Gal(M/K) => τ α₀) := by
    have := (IsGalois.normalBasis K M).linearIndependent
    convert this using 1
    funext τ
    exact (IsGalois.normalBasis_apply τ).symm
  obtain ⟨d, hd, hint⟩ := IsAlgebraic.exists_integral_multiple
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M |>.mpr (.of_finite ℚ α₀))
  refine ⟨d • α₀, ?_, hint⟩
  have h_log_le_linear : (d : K) ≠ 0 := by exact_mod_cast hd
  have := hli.units_smul (fun _ => Units.mk0 (d : K) h_log_le_linear)
  convert this using 1
  funext τ
  rw [map_zsmul]
  show d • τ α₀ = (Units.mk0 (d : K) h_log_le_linear) • τ α₀
  rw [Units.smul_def, Units.val_mk0, Int.cast_smul_eq_zsmul]

private theorem additive_iterated_endomorphism {G : Type*} [CommGroup G] (φ : G →* G) (i : ℕ)
    (x : Additive G) : (comm_group_hom_to_additive_end φ ^ i) x = Additive.ofMul (φ^[i] x.toMul) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ]
    show (comm_group_hom_to_additive_end φ ^ i) (comm_group_hom_to_additive_end φ x) = _
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem additive_product_of_iterates {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (x : Additive G) :
    sum_of_iterated_endomorphism (comm_group_hom_to_additive_end φ) n x = Additive.ofMul (∏ i ∈ Finset.range n, φ^[i] x.toMul) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ofMul_mul, ← ih, ← additive_iterated_endomorphism]
    simp only [sum_of_iterated_endomorphism, Finset.sum_range_succ]
    rfl

private theorem iterate_n_implies_order_dvd_n {G : Type*} [CommGroup G] (φ : G →* G) (n : ℕ)
    (h : ∀ x, φ^[n] x = x) : comm_group_hom_to_additive_end φ ^ n = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  exact (additive_iterated_endomorphism φ n x).trans (by rw [h]; rfl)

private noncomputable def restrict_normal_to_gal {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) : W →* W :=
  (φ.comp W.subtype).codRestrict W fun x => h x x.2

private theorem restrict_endomorphism_coeq {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (i : ℕ) (x : W) : ((restrict_normal_to_gal φ W h)^[i] x : G) = φ^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

private theorem restrict_endomorphism_fixed_point_conditions {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (h : ∀ u ∈ W, φ u ∈ W) (n : ℕ)
    (h0 : ∀ u ∈ W, φ u = u → ∃ w ∈ W, ∏ i ∈ Finset.range n, φ^[i] w = u)
    (h1 : ∀ u ∈ W, ∏ i ∈ Finset.range n, φ^[i] u = 1 → ∃ w ∈ W, u * φ w = w) :
    finite_kernel_image_at_n (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n ∧ rational_cardinality_ratio (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n = 1 := by
  have hs0 : Subsingleton (quotient_ker_one_minus_sigma_mod_range (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n) := by
    suffices hz : ∀ a : quotient_ker_one_minus_sigma_mod_range (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n)
      have hx : (1 - comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      have hfix : restrict_normal_to_gal φ W h u = u := by
        have h2 : u / restrict_normal_to_gal φ W h u = 1 := congrArg Additive.toMul hx
        exact (div_eq_one.mp h2).symm
      have numerator_block_neg : φ (u : G) = u := congrArg Subtype.val hfix
      obtain ⟨w, hw, hwu⟩ := h0 u u.2 numerator_block_neg
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      refine (additive_product_of_iterates _ n _).trans ?_
      rw [hxu]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_finsetProd]
      simp_rw [restrict_endomorphism_coeq]
      exact hwu
  have hs1 : Subsingleton (quotient_ker_sum_mod_range_one_minus_sigma (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n) := by
    suffices hz : ∀ a : quotient_ker_sum_mod_range_one_minus_sigma (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n, a = 0 from
      ⟨fun a b => by rw [hz a, hz b]⟩
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      apply (QuotientAddGroup.eq_zero_iff x).mpr
      show (x : Additive W) ∈ AddMonoidHom.range (1 - comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h))
      have hx : sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n (x : Additive W) = 0 := x.2
      set u : W := Additive.toMul (x : Additive W) with hu
      have hxu : (x : Additive W) = Additive.ofMul u := rfl
      rw [show sum_of_iterated_endomorphism (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n (x : Additive W) = _ from additive_product_of_iterates _ n _] at hx
      have h2 : ∏ i ∈ Finset.range n, (restrict_normal_to_gal φ W h)^[i] u = 1 := congrArg Additive.toMul hx
      have h3 : ∏ i ∈ Finset.range n, φ^[i] (u : G) = 1 := by
        have := congrArg Subtype.val h2
        rw [SubmonoidClass.coe_finsetProd] at this
        simp_rw [restrict_endomorphism_coeq] at this
        exact this
      obtain ⟨w, hw, hwu⟩ := h1 u u.2 h3
      refine ⟨Additive.ofMul ⟨w, hw⟩, ?_⟩
      rw [hxu]
      show Additive.ofMul (⟨w, hw⟩ / restrict_normal_to_gal φ W h ⟨w, hw⟩ : W) = Additive.ofMul u
      congr 1
      apply Subtype.ext
      show w / φ w = u
      rw [div_eq_iff_eq_mul]
      exact hwu.symm
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rw [rational_cardinality_ratio, Nat.card_of_subsingleton (0 : quotient_ker_one_minus_sigma_mod_range (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n),
    Nat.card_of_subsingleton (0 : quotient_ker_sum_mod_range_one_minus_sigma (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W h)) n)]
  norm_num

private theorem multiplicativity_of_determinant_decomposition {G : Type*} [CommGroup G] (φ : G →* G) (W : Subgroup G)
    (hW : ∀ u ∈ W, φ u ∈ W) (n : ℕ) (hφ : ∀ u, φ^[n] u = u) :
    finite_kernel_image_at_n (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W hW)) n →
      finite_kernel_image_at_n (comm_group_hom_to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n →
        finite_kernel_image_at_n (comm_group_hom_to_additive_end φ) n ∧ rational_cardinality_ratio (comm_group_hom_to_additive_end φ) n =
          rational_cardinality_ratio (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W hW)) n *
            rational_cardinality_ratio (comm_group_hom_to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hA : comm_group_hom_to_additive_end (restrict_normal_to_gal φ W hW) ^ n = 1 :=
    iterate_n_implies_order_dvd_n _ n fun x => Subtype.ext ((restrict_endomorphism_coeq φ W hW n x).trans (hφ x))
  have hB : comm_group_hom_to_additive_end φ ^ n = 1 := iterate_n_implies_order_dvd_n φ n hφ
  have is_match_at : ∀ (i : ℕ) (u : G), (QuotientGroup.map W W φ fun u hu => hW u hu)^[i]
      (QuotientGroup.mk u : G ⧸ W) = QuotientGroup.mk (φ^[i] u) := by
    intro i
    induction i with
    | zero => intro u; rfl
    | succ i ih =>
      intro u
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      rfl
  have hC : comm_group_hom_to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu) ^ n = 1 := by
    refine iterate_n_implies_order_dvd_n _ n fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H u => rw [is_match_at, hφ]
  have hf : Function.Injective (MonoidHom.toAdditive W.subtype) := by
    intro a b hab
    exact congrArg Additive.ofMul (Subtype.ext hab)
  have hg : Function.Surjective (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro q
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective W (Additive.toMul q)
    exact ⟨Additive.ofMul u, congrArg Additive.ofMul hu⟩
  have hfg : Function.Exact (MonoidHom.toAdditive W.subtype)
      (MonoidHom.toAdditive (QuotientGroup.mk' W)) := by
    intro y
    constructor
    · intro hy
      have hy' : (QuotientGroup.mk' W (Additive.toMul y)) = 1 := congrArg Additive.toMul hy
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy'
      exact ⟨Additive.ofMul ⟨_, hy'⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr (Additive.toMul x).2)
  have hex := short_exact_sequence_invariant_product (comm_group_hom_to_additive_end (restrict_normal_to_gal φ W hW)) (comm_group_hom_to_additive_end φ)
    (comm_group_hom_to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n (MonoidHom.toAdditive W.subtype)
    (MonoidHom.toAdditive (QuotientGroup.mk' W)) hf hg hfg (fun _ => rfl) (fun _ => rfl) hA hB hC
  exact hex.1

private theorem transfer_invariant_via_comap {G H : Type*} [CommGroup G] [CommGroup H]
    (φ : G →* G) (W : Subgroup G) (hW : ∀ u ∈ W, φ u ∈ W)
    (ψ : H →* H) (ι : H →* G) (hι : ∀ y, φ (ι y) = ι (ψ y))
    (hsurj : ∀ x : G, ∃ y : H, ∃ w ∈ W, x = ι y * w) (n : ℕ)
    (hψ : ∀ w ∈ W.comap ι, ψ w ∈ W.comap ι) :
    (finite_kernel_image_at_n (comm_group_hom_to_additive_end (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n →
      finite_kernel_image_at_n (comm_group_hom_to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n) ∧
    rational_cardinality_ratio (comm_group_hom_to_additive_end (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw)) n =
      rational_cardinality_ratio (comm_group_hom_to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu)) n := by
  have hs : Function.Surjective ((QuotientGroup.mk' W).comp ι) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨y, w, hw, rfl⟩ := hsurj x
      refine ⟨y, ?_⟩
      show (QuotientGroup.mk (ι y) : G ⧸ W) = QuotientGroup.mk (ι y * w)
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hw
  have hk : W.comap ι = ((QuotientGroup.mk' W).comp ι).ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let e : H ⧸ W.comap ι ≃* G ⧸ W := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hs)
  have he : ∀ a, MulEquiv.toAdditive e (comm_group_hom_to_additive_end (QuotientGroup.map (W.comap ι) (W.comap ι) ψ fun w hw => hψ w hw) a) =
      comm_group_hom_to_additive_end (QuotientGroup.map W W φ fun u hu => hW u hu) (MulEquiv.toAdditive e a) := by
    intro a
    show Additive.ofMul (e (QuotientGroup.map (W.comap ι) (W.comap ι) ψ (fun w hw => hψ w hw) (Additive.toMul a))) =
      Additive.ofMul (QuotientGroup.map W W φ (fun u hu => hW u hu) (e (Additive.toMul a)))
    congr 1
    generalize Additive.toMul a = q
    induction q using QuotientGroup.induction_on with
    | H y =>
      show (QuotientGroup.mk (ι (ψ y)) : G ⧸ W) = QuotientGroup.mk (φ (ι y))
      rw [hι]
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := equivariant_endo_quotient_iso _ _ n (MulEquiv.toAdditive e) he
  refine ⟨fun hf => ?_, ?_⟩
  · have := hf.1
    have := hf.2
    exact ⟨Finite.of_equiv _ e0.toEquiv, Finite.of_equiv _ e1.toEquiv⟩
  · unfold rational_cardinality_ratio
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private theorem tensor_product_norm_trace_formula (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), (base_tag_true K M F σ)^[i] x = norm_from_origin K M F x := by
  classical
  unfold norm_from_origin
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rw [Finset.coe_range]
    exact pow_injOn_Iio_orderOf
  · intro τ _
    obtain ⟨i, hi, hτ⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hσ τ))
    exact ⟨i, hi, hτ⟩
  · intro i _
    exact (tensor_action_pow σ i x).symm

private theorem unit_iterate_coeq (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (u : (F ⊗[K] M)ˣ) :
    (((units_map_tensor_equiv K M F σ)^[i] u : (F ⊗[K] M)ˣ) : F ⊗[K] M) = (base_tag_true K M F σ)^[i] u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem adic_galois_determinant_formula (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    finite_kernel_image_at_n (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ) ∧
      rational_cardinality_ratio (comm_group_hom_to_additive_end (units_map_tensor_equiv K M (v.adicCompletion K) σ)) (orderOf σ) =
        ((orderOf σ / fiber_cardinality_over_ideal K M v.asIdeal : ℕ) : ℚ) := by
  classical
  obtain ⟨α, hα, hint⟩ := galois_normal_element_exists K M
  obtain ⟨c, h1, hmul⟩ := lattice_ring_structure_exists (v := v) α hα hint
  have hj : (c : ℤ) < (c : ℤ) + 1 := by omega
  have h_mem_iff_2 := unit_iff_minus_one_in_filtration (v := v) α hα c hmul _ hj
  have range_subset_w : ∀ u ∈ adic_principal_congruence_subgroup K M v α ((c : ℤ) + 1),
      units_map_tensor_equiv K M (v.adicCompletion K) σ u ∈ adic_principal_congruence_subgroup K M v α ((c : ℤ) + 1) := by
    intro u hu
    rw [h_mem_iff_2] at hu ⊢
    have he : ((units_map_tensor_equiv K M (v.adicCompletion K) σ u : (v.adicCompletion K ⊗[K] M)ˣ) :
        v.adicCompletion K ⊗[K] M) - 1 =
        base_tag_true K M (v.adicCompletion K) σ ((u : v.adicCompletion K ⊗[K] M) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [he]
    exact filtration_galois_invariance α σ _ _ hu
  have phi_coeff_eq : ∀ u, (units_map_tensor_equiv K M (v.adicCompletion K) σ)^[orderOf σ] u = u := by
    intro u
    apply Units.ext
    rw [unit_iterate_coeq, ← tensor_action_pow, pow_orderOf_eq_one, matrix_vec_mul_one]
  have inner_product_nonneg_3 := galois_coherent_filtering (v := v) α hα c hmul _ hj σ hσ
  have h0 : ∀ u ∈ adic_principal_congruence_subgroup K M v α ((c : ℤ) + 1), units_map_tensor_equiv K M (v.adicCompletion K) σ u = u →
      ∃ w ∈ adic_principal_congruence_subgroup K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
        (units_map_tensor_equiv K M (v.adicCompletion K) σ)^[i] w = u := by
    intro u hu hfix
    have hact : base_tag_true K M (v.adicCompletion K) σ u = u := congrArg Units.val hfix
    obtain ⟨w, hw, norm_sq_bound_6⟩ := inner_product_nonneg_3.1 u ((h_mem_iff_2 u).mp hu) hact
    refine ⟨w, (h_mem_iff_2 w).mpr hw, Units.ext ?_⟩
    rw [Units.coe_prod]
    simp_rw [unit_iterate_coeq]
    rw [tensor_product_norm_trace_formula K M _ σ hσ]
    exact norm_sq_bound_6
  have h_coeff_eq_5 : ∀ u ∈ adic_principal_congruence_subgroup K M v α ((c : ℤ) + 1), ∏ i ∈ Finset.range (orderOf σ),
      (units_map_tensor_equiv K M (v.adicCompletion K) σ)^[i] u = 1 →
      ∃ w ∈ adic_principal_congruence_subgroup K M v α ((c : ℤ) + 1), u * units_map_tensor_equiv K M (v.adicCompletion K) σ w = w := by
    intro u hu hp
    have hn1 : norm_from_origin K M (v.adicCompletion K) u = 1 := by
      rw [← tensor_product_norm_trace_formula K M _ σ hσ]
      have h2 := congrArg Units.val hp
      rw [Units.coe_prod] at h2
      simp_rw [unit_iterate_coeq] at h2
      simpa using h2
    obtain ⟨w, hw, huw⟩ := inner_product_nonneg_3.2 u ((h_mem_iff_2 u).mp hu) hn1
    exact ⟨w, (h_mem_iff_2 w).mpr hw, Units.ext (by rw [Units.val_mul]; exact huw)⟩
  have hb := integral_element_subgroup_construction (v := v) α hα hint c h1 hmul _ hj
  dsimp only at hb
  obtain ⟨hψ, h_w_nonneg_2, monic_mapped⟩ := hb
  have hι : ∀ y : Mˣ, units_map_tensor_equiv K M (v.adicCompletion K) σ
      (Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y) =
      Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom (Units.map (σ : M →* M) y) := by
    intro y
    apply Units.ext
    show base_tag_true K M (v.adicCompletion K) σ (Algebra.TensorProduct.includeRight (y : M)) =
      Algebra.TensorProduct.includeRight (σ (y : M))
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      tensor_action_on_pure_tensor]
  have hsurj : ∀ x : (v.adicCompletion K ⊗[K] M)ˣ, ∃ y : Mˣ, ∃ w ∈ adic_principal_congruence_subgroup K M v α ((c : ℤ) + 1),
      x = Units.map (Algebra.TensorProduct.includeRight :
        M →ₐ[K] (v.adicCompletion K ⊗[K] M)).toMonoidHom y * w := by
    intro x
    obtain ⟨y, w, hw, hx⟩ := unit_factorization_adic (v := v) α hα c hmul _ hj x
    exact ⟨y, w, hw, Units.ext (by rw [Units.val_mul, hx]; rfl)⟩
  obtain ⟨h_finite_subset, q_monic_lift⟩ := restrict_endomorphism_fixed_point_conditions _ _ range_subset_w (orderOf σ) h0 h_coeff_eq_5
  obtain ⟨h_q_plus_one_bound, card_lower_bound_5⟩ := galois_quotient_order_formula σ hσ v.asIdeal v.isMaximal _ (hψ σ) h_w_nonneg_2 monic_mapped
  obtain ⟨analytic_approx, iterated_tower_bounds_2⟩ := transfer_invariant_via_comap _ _ range_subset_w _ _ hι hsurj (orderOf σ) (hψ σ)
  obtain ⟨hfin, heq⟩ := multiplicativity_of_determinant_decomposition _ _ range_subset_w (orderOf σ) phi_coeff_eq h_finite_subset (analytic_approx h_q_plus_one_bound)
  exact ⟨hfin, by rw [heq, q_monic_lift, ← iterated_tower_bounds_2, card_lower_bound_5, one_mul]⟩

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
