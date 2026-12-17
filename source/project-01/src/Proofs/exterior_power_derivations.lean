module
public import Proofs.height_one_spectrum_cover
public import Proofs.adjoin_transitivity_valuation
public import Proofs.compatible_valuation_transitivity
public import Proofs.valuation_ramification_tensor

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.exterior_power_derivations
open NumberField IsDedekindDomain Module KaehlerDifferential determinant_bound_composition
open scoped Nat

section subalgebra_extension_existence
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem exterior_power_linear_combination_exterior_power_derivations (O : Subring K) (v : Fin n → V) (α : Fin n → Fin n → K)
    (hα : ∀ i k, α i k ∈ O) : ∃ F ∈ O,
    exteriorPower.ιMulti K n (fun i => ∑ k, α i k • v k) = F • exteriorPower.ιMulti K n v := by
  classical
  have hsum := (exteriorPower.ιMulti K n (M := V)).toMultilinearMap.map_sum (fun i k => α i k • v k)
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  have key : ∀ s : Fin n → Fin n, ∃ F ∈ O,
      exteriorPower.ιMulti K n (fun i => α i (s i) • v (s i)) = F • exteriorPower.ιMulti K n v := by
    intro s
    rw [AlternatingMap.map_smul_univ]
    by_cases hs : Function.Injective s
    · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
      have zv_pow_eq_one : (fun i => v (s i)) = v ∘ σ := rfl
      refine ⟨(∏ i, α i (s i)) * ((Equiv.Perm.sign σ : ℤ) : K),
        O.mul_mem (O.prod_mem fun i _ => hα _ _) (intCast_mem O _), ?_⟩
      rw [zv_pow_eq_one, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_smul]
    · have ratio_le_sum_cross : ¬Function.Injective (fun i => v (s i)) := fun h => hs h.of_comp
      exact ⟨0, O.zero_mem, by
        rw [AlternatingMap.map_eq_zero_of_not_injective _ _ ratio_le_sum_cross, smul_zero, zero_smul]⟩
  choose F hF heq using key
  exact ⟨∑ s, F s, O.sum_mem fun s _ => hF s, by
    rw [hsum, Finset.sum_smul]; exact Finset.sum_congr rfl fun s _ => heq s⟩

end subalgebra_extension_existence

theorem derivative_exterior_power_span {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (O : Subring K) (T : Fin g → K)
    (h_deformation : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧ D L K f = ∑ i, a i • D L K (T i))
    (ω : ⋀[K]^g Ω[K⁄L]) (h : differential_form_generated_by L (O : Set K) ω) :
    ∃ F ∈ O, ω = F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := h
  have key : ∀ j, ∃ F ∈ O, exteriorPower.ιMulti K g (fun i => D L K (f j i)) =
      F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
    intro j
    choose α hα hD using fun i => h_deformation (f j i) ((hmem j).2 i)
    obtain ⟨F, hF, factorization_eq_2⟩ := exterior_power_linear_combination_exterior_power_derivations O (fun i => D L K (T i)) α hα
    refine ⟨F, hF, ?_⟩
    rw [← factorization_eq_2]
    congr 1
    funext i
    exact hD i
  choose F hF heq using key
  refine ⟨∑ j, a j * F j, O.sum_mem fun j _ => O.mul_mem (hmem j).1 (hF j), ?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [heq j, smul_smul]

section number_field_compositum
variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  [Algebra K K']

theorem adjoin_range_is_top_exterior_power_derivations (j : L →+* L')
    (hj : commuting_square_compatible j (algebraMap L K) (algebraMap L' K') (algebraMap K K')) :
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ := by
  set A := IntermediateField.adjoin L' (Set.range (algebraMap K K'))
  have hsub : Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) ≤
      A.toSubfield := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      exact A.algebraMap_mem l
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hj.2.2] at hsub
  exact eq_top_iff.mpr fun z _ => hsub (Subfield.mem_top z)

theorem derivative_basis_transfer [NumberField L] [NumberField L'] {g : ℕ}
    (m₀ : transcendence_basis_data_gaussian_theta_transformations L K g) (j : L →+* L')
    (hj : commuting_square_compatible j (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (halg : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) :
    ∃ B : Basis (Fin g) K' Ω[K'⁄L'], ∀ i, B i = D L' K' (algebraMap K K' (m₀.coord i : K)) := by
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have htop := adjoin_range_is_top_exterior_power_derivations j hj
  have subfield_membership_2 := valuation_ramification_tensor_field.tensor_product_is_field (K := L) (E := K) (F := L')
    fun x hx => halg x hx.isAlgebraic
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) :=
    valuation_ramification_tensor_field.ring_hom_from_field_injective subfield_membership_2 (Algebra.TensorProduct.productMap _ _).toRingHom
  have hx := transcendence_basis_preserved_adjoin_transitivity_valuation (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis
    hinj htop
  exact derivations_form_basis_adjoin_transitivity_valuation _ hx.1
    (adjoin_eq_top_is_algebraic (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis.isAlgebraic_field
      htop)

end number_field_compositum

theorem exterior_power_scaling_identity {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (u : Fin g → K') (u₀ : Fin g → L') (r : ℕ) (hr : (r : K') ≠ 0 ∨ g = 0) :
    exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) = ((r : K') ^ g) •
      exteriorPower.ιMulti K' g (fun i => D L' K' ((u i - algebraMap L' K' (u₀ i)) / r)) := by
  rcases hr with hr | rfl
  · have hinv : ((r : K'))⁻¹ = algebraMap L' K' ((r : L'))⁻¹ := by rw [map_inv₀, map_natCast]
    have hT : (fun i => D L' K' (u i)) =
        fun i => (r : K') • D L' K' ((u i - algebraMap L' K' (u₀ i)) / r) := by
      funext i
      rw [div_eq_mul_inv, hinv, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add,
        map_sub, Derivation.map_algebraMap, sub_zero, smul_smul, ← hinv, mul_inv_cancel₀ hr,
        one_smul]
    rw [hT, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [pow_zero, one_smul]
    congr 1
    funext i
    exact i.elim0

theorem valuation_bound_main_statement_holds : height_one_spectrum_transfer.exterior_power_derivations := by
  intro intro_hypothesis_15 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ hy hInt group_convolution_form halg L' K' _ _ _ _ _ j hj w'
    ⟨enumerate_c_and_d, u₀, r, O, hdvd, h_idempotent_8, hx0, h_inv_two_real_le_one, eventually_near_zero⟩ c hc
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' :=
    ((algebraMap (intermediate_field_from_ratio hM ρ) K').comp (algebraMap L (intermediate_field_from_ratio hM ρ))).toAlgebra
  haveI : IsScalarTower L (intermediate_field_from_ratio hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have h_s_lt_j_plus_l : ∀ x : L, algebraMap L K' x = algebraMap L' K' (j x) := fun x => RingHom.congr_fun hj.1 x
  obtain ⟨B, hB⟩ := derivative_basis_transfer m₀ j hj halg
  have he : exteriorPower.ιMulti K' g B ≠ 0 := exterior_power_basis_nonzero B
  set κ := algebraMap (intermediate_field_from_ratio hM ρ) K' (m₀.coeff : intermediate_field_from_ratio hM ρ) with kappa_def_2
  have hκ : κ ≠ 0 := by
    rw [kappa_def_2]
    refine (map_ne_zero_iff _ (algebraMap (intermediate_field_from_ratio hM ρ) K').injective).2 ?_
    intro h
    exact m₀.coeff_ne_zero (by simpa using h)
  have kahler_gen_eq : m₀.canonical_kahler_generator L' K' = κ • exteriorPower.ιMulti K' g B := by
    rw [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator]
    congr 2
    funext i
    exact (hB i).symm
  have kahler_gen_ne_zero : m₀.canonical_kahler_generator L' K' ≠ 0 := by
    rw [kahler_gen_eq]
    exact smul_ne_zero hκ he
  set u : Fin g → K' := fun i => sum_over_coefficient_times_generator hM ρ (enumerate_c_and_d i.succ) / sum_over_coefficient_times_generator hM ρ (enumerate_c_and_d 0)
    with h_u_exists_2
  set T : Fin g → K' := fun i => (u i - algebraMap L' K' (u₀ i)) / r with newton_map
  have hr : (r : K') ≠ 0 ∨ g = 0 := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · exact Or.inr hg
    · refine Or.inl (Nat.cast_ne_zero.2 ?_)
      rintro rfl
      rw [zero_pow hg.ne'] at hdvd
      exact pow_ne_zero _ (Nat.factorial_ne_zero δ) (zero_dvd_iff.1 hdvd)
  have h_dual_deriv_2 := exterior_power_scaling_identity u u₀ r hr
  set τ := B.det fun i => D L' K' (T i) with h_tau_def
  have h_d_in_adjoin : exteriorPower.ιMulti K' g (fun i => D L' K' (T i)) = τ • exteriorPower.ιMulti K' g B :=
    exterior_power_Multi_basis_change B _
  have hreg : differential_form_generated_by L' (O : Set K') (algebraMap L' K' c • m.canonical_kahler_generator L' K') :=
    hc O eventually_near_zero.smooth fun x => O.algebraMap_mem x
  obtain ⟨simultaneous_diagonalization_data, hFc, h_f_eq_enreal⟩ := derivative_exterior_power_span O.toSubring T eventually_near_zero.span _ hreg
  have sym_implies := intro_hypothesis_15 g L (intermediate_field_from_ratio hM ρ) m m₀ a L' K' group_convolution_form
  have v_le_bound_expr : algebraMap L' K' c * algebraMap L' K' (j a) * κ = simultaneous_diagonalization_data * τ := by
    apply smul_left_injective K' he
    simp only
    rw [sym_implies, kahler_gen_eq, h_d_in_adjoin, smul_smul, smul_smul, h_s_lt_j_plus_l] at h_f_eq_enreal
    rw [smul_smul] at h_f_eq_enreal
    rw [← h_f_eq_enreal, mul_assoc]
  have hy' : (fun b => j (y b)) ≠ 0 := by
    intro h
    apply hy
    funext b
    exact j.injective (by simpa using congrFun h b)
  obtain ⟨b, hyb, -, h_place_attained⟩ := sup_finite_place_attained w' (fun b => j (y b)) hy'
  have h_j_yb_ne_zero : j (y b) ≠ 0 := hyb
  have h_yb_ne_zero : y b ≠ 0 := fun h => h_j_yb_ne_zero (by simp [h])
  set Y := algebraMap L' K' (j (y b)) with h_y_def_3
  have hY : Y ≠ 0 := (map_ne_zero_iff _ (algebraMap L' K').injective).2 hyb
  set β := (r : K') ^ g * τ / (Y ^ 2 * κ) with beta_def
  have hβ : exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) =
      β • (algebraMap L K' (y b ^ 2) • m₀.canonical_kahler_generator L' K') := by
    rw [h_dual_deriv_2, h_d_in_adjoin, kahler_gen_eq, smul_smul, smul_smul, smul_smul, h_s_lt_j_plus_l, map_pow, map_pow]
    congr 1
    rw [beta_def, ← h_y_def_3]
    field_simp
  have hI := hInt L' K' b enumerate_c_and_d β h_yb_ne_zero hx0 kahler_gen_ne_zero hβ
  let val_subring : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := eventually_near_zero.smooth.1 }
  have hcst : ∀ e : L', w'.valuation L' e ≤ 1 → algebraMap L' K' e ∈ val_subring :=
    fun e he => (eventually_near_zero.above e).2 he
  have h_norm_not_dvd : (N₁ : K') * β ∈ val_subring := by
    refine integral_element_in_valuation_subring_adjoin_transitivity_valuation val_subring _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨wronskian_2x2, rfl⟩) | ⟨c', rfl⟩) | ⟨c', rfl⟩))
    · exact hcst _ (w'.valuation_le_one ⟨(e : L'), e.2⟩)
    · exact hcst _ (h_idempotent_8 _ _)
    · show algebraMap L K' (y c' / y b) ∈ val_subring
      rw [h_s_lt_j_plus_l, map_div₀]
      exact hcst _ (by simpa using h_place_attained c')
    · exact h_inv_two_real_le_one c'
  have hz : algebraMap L' K' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) =
      simultaneous_diagonalization_data * ((N₁ : K') * β) := by
    rw [beta_def]
    simp only [map_div₀, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow, ← h_y_def_3]
    field_simp
    linear_combination ((N₁ : K') * (r : K') ^ g) * v_le_bound_expr
  have complex_sign_to_zmod2 : w'.valuation L' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) ≤ 1 :=
    (eventually_near_zero.above _).1 (hz ▸ O.mul_mem hFc h_norm_not_dvd)
  obtain ⟨q, hq⟩ := hdvd
  have integral_valued_implies_bounded_denominator : w'.valuation L' (q : L') ≤ 1 := by simpa using w'.valuation_le_one (q : 𝓞 L')
  refine ⟨b, ?_⟩
  have hsplit : c * j (a * ((N₁ * δ ! ^ (6 * g) : ℕ) : L)) =
      (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) * (q : L') * j (y b) ^ 2 := by
    rw [hq]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow]
    field_simp <;> ring
  rw [hsplit, map_mul, map_mul]
  calc _ ≤ 1 * 1 * w'.valuation L' (j (y b)) ^ 2 := by
        rw [map_pow]; exact mul_le_mul' (mul_le_mul' complex_sign_to_zmod2 integral_valued_implies_bounded_denominator) le_rfl
    _ = _ := by rw [one_mul, one_mul]

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.exterior_power_derivations
