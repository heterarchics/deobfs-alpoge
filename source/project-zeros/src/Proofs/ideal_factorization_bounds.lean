import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.coprime_ideal_residue
import Proofs.height_one_valuation_props
import Proofs.congruence_unit_subgroup
import Proofs.coprime_ideal_quotient
import Proofs.ideal_class_nonempty
import Proofs.real_embedding_norm
import Proofs.prime_ideal_above_lift
import Proofs.inertia_degree_divisibility

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma lemma_unit_in_v_valuation (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (h_ay_eq_x : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ congruence_unit_subgroup K q 0 := by
  obtain ⟨t, htA, helper_prop_in_P⟩ := Set.not_subset.mp hA
  have fderiv_input : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp fderiv_input
  have h_deformation : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' h_deformation
  have h_exists_u_2 : u ∉ q := by
    intro h_exists_u_2
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr h_exists_u_2)
    rcases (hq.mul_le).mp h1 with h | h
    · exact helper_prop_in_P ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [unit_membership_in_congruence_subgroup q 0 a]
  refine ⟨u, t, h_exists_u_2, helper_prop_in_P, ?_, by simp⟩
  have y_upper_bound : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ y_upper_bound
  rw [hu', ← h_ay_eq_x]
  ring

private lemma lemma_count_zero_for_other_primes (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, Prime P ∧ P ≠ v.asIdeal) :
    FractionalIdeal.count K v ((s.prod : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P s ih =>
    have hP := hs P (Multiset.mem_cons_self P s)
    have ih' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
    have hs0 : s.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      exact (hs 0 (Multiset.mem_cons_of_mem h0)).1.ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hP.1.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hs0), ih', add_zero]
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hP.1, hP.1.ne_zero⟩
    have hw : w ≠ v := fun h => hP.2 (by rw [← h])
    exact FractionalIdeal.count_maximal_coprime K v hw

private lemma lemma_ideal_factorization_split (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = product_of_coprime_factors S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold product_of_coprime_factors
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm

private lemma lemma_prime_in_S_from_bound (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, left_kernel_of_one_minus_eps, h_mem_10⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at left_kernel_of_one_minus_eps
  have h_not_le : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J left_kernel_of_one_minus_eps.1
  have h_max_image_2 : J.IsMaximal := (Ideal.isPrime_of_prime h_not_le).isMaximal h_not_le.ne_zero
  rw [← h_max_image_2.eq_of_le hq.ne_top h_mem_10]
  exact not_not.mp left_kernel_of_one_minus_eps.2

private lemma lemma_ideal_le_prime_power (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ summand_weight K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (summand_weight K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold summand_weight
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd

omit [NumberField K] in
private lemma lemma_ideal_product_rearrangement (sum_x_coords cross_term_matrix Rx sign_stabilization_ackermann_bounds sα sβ n1 m1 composite_ceil double_poly_map approximation_height_bounds dyadic_lattice_vanishing ideal_product ideal_product_2 : Ideal (𝓞 K))
    (hrel : sα * approximation_height_bounds * sum_x_coords = sβ * dyadic_lattice_vanishing * cross_term_matrix) (h1 : n1 * approximation_height_bounds = m1 * ideal_product) (h2 : composite_ceil * dyadic_lattice_vanishing = double_poly_map * ideal_product_2) :
    sum_x_coords * Rx * sα * m1 * composite_ceil * (sign_stabilization_ackermann_bounds * ideal_product) * (approximation_height_bounds * dyadic_lattice_vanishing) =
      cross_term_matrix * sign_stabilization_ackermann_bounds * sβ * n1 * double_poly_map * (Rx * ideal_product_2) * (approximation_height_bounds * dyadic_lattice_vanishing) := by
  calc sum_x_coords * Rx * sα * m1 * composite_ceil * (sign_stabilization_ackermann_bounds * ideal_product) * (approximation_height_bounds * dyadic_lattice_vanishing)
        = (sα * approximation_height_bounds * sum_x_coords) * (composite_ceil * dyadic_lattice_vanishing) * (Rx * sign_stabilization_ackermann_bounds * m1 * ideal_product) := by ring
    _ = (sβ * dyadic_lattice_vanishing * cross_term_matrix) * (double_poly_map * ideal_product_2) * (Rx * sign_stabilization_ackermann_bounds * m1 * ideal_product) := by rw [hrel, h2]
    _ = (m1 * ideal_product) * (sβ * dyadic_lattice_vanishing * cross_term_matrix * double_poly_map * ideal_product_2 * Rx * sign_stabilization_ackermann_bounds) := by ring
    _ = (n1 * approximation_height_bounds) * (sβ * dyadic_lattice_vanishing * cross_term_matrix * double_poly_map * ideal_product_2 * Rx * sign_stabilization_ackermann_bounds) := by rw [h1]
    _ = cross_term_matrix * sign_stabilization_ackermann_bounds * sβ * n1 * double_poly_map * (Rx * ideal_product_2) * (approximation_height_bounds * dyadic_lattice_vanishing) := by ring

theorem theorem_index_bound_with_prime_set (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : ideal_divisibility_property M fun Q => Q.under (𝓞 K) ∈ T) :
    (restricted_congruence_subgroup K M (T ∪ support_function_set K m) (summand_weight K m) ⊔ comaximal_congruence_subgroup K (T ∪ support_function_set K m)).index ≤
      equiv_class_count K M m := by
  classical
  have hS : support_function_set K m ⊆ T ∪ support_function_set K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := exists_hom_from_units_to_residue (M := M) m hm (T ∪ support_function_set K m) hS
  have hpos := target_set_nonempty (M := M) m hm
  have hfin : Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [sign_maps_zeta_bounds.card_coprime_ideal_quotient]
    exact hpos.ne'
  have existence_of_differentiable_determinant_function : Φ.ker.index ≤ equiv_class_count K M m := by
    rw [Subgroup.index_ker, ← sign_maps_zeta_bounds.card_coprime_ideal_quotient]
    calc Nat.card Φ.range ≤ Nat.card (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (sign_maps_zeta_bounds.coprime_ideal_quotient_type K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have h_ker_index_pos : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices valuation_bound_2 : Φ.ker ≤ restricted_congruence_subgroup K M (T ∪ support_function_set K m) (summand_weight K m) ⊔ comaximal_congruence_subgroup K (T ∪ support_function_set K m) from
    (Nat.le_of_dvd h_ker_index_pos (Subgroup.index_dvd_of_le valuation_bound_2)).trans existence_of_differentiable_determinant_function
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have y_hyp : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have unit_factorization : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) y_hyp)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have h_phi_eq_units : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) y_hyp) := by
    rw [unit_factorization, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have aeval_gen_zero := congrArg Units.val h_phi_eq_units
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, sign_maps_zeta_bounds.mk_eq_iff_congruent] at aeval_gen_zero
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := aeval_gen_zero
  obtain ⟨approx_condition, a₁, b₁, ha₁, hb₁, comap_eq_p, h_a_2, h_remainder_bound_3⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, h_bound_exponent_eq, h_last⟩ := hM B hB
  have noetherian_factorization : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have valuation_bound_submodule_2 : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have h_cubic_bound_11 : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := h_cubic_bound_11 a₁ b₁ A approx_condition h_a_2
  have hN2 := h_cubic_bound_11 a₂ b₂ B JB h_bound_exponent_eq
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := lemma_ideal_factorization_split (T ∪ support_function_set K m) _ hx'
  have unique_derivation_implies_homogeneous_irreducibility := lemma_ideal_factorization_split (T ∪ support_function_set K m) _ hy'
  obtain ⟨Rx, h_config_exists⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ support_function_set K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨sign_stabilization_ackermann_bounds, r_eq_aeval_ratio⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ support_function_set K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← h_config_exists] at hxs
  rw [← r_eq_aeval_ratio] at unique_derivation_implies_homogeneous_irreducibility
  have h_prime_ideal_in_union : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ support_function_set K m :=
    fun q hq h => lemma_prime_in_S_from_bound _ _ q hq (h_config_exists ▸ h)
  have prime_in_union : ∀ q : Ideal (𝓞 K), q.IsPrime → sign_stabilization_ackermann_bounds ≤ q → q ∈ T ∪ support_function_set K m :=
    fun q hq h => lemma_prime_in_S_from_bound _ _ q hq (r_eq_aeval_ratio ▸ h)
  have h_rel_norm_ne_zero : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (sign_stabilization_ackermann_bounds * Ideal.relNorm (𝓞 K) approx_condition) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ h_rel_norm_ne_zero
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, unique_derivation_implies_homogeneous_irreducibility]
    exact lemma_ideal_product_rearrangement _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have h_is_integral_9 : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have preimage_elem : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have m_admissibility : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (m_admissibility _ hb₁) (m_admissibility _ ha₂)) (mul_ne_zero (m_admissibility _ ha₁) (m_admissibility _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [m_admissibility _ ha₁, m_admissibility _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← noetherian_factorization, ← noetherian_factorization, ← noetherian_factorization, ← noetherian_factorization]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ norm_units_subgroup K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) preimage_elem * (Units.mk0 (α : K) h_is_integral_9)⁻¹ * n⁻¹
  have height_of_ring_hom_image : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [height_of_ring_hom_image]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [restricted_congruence_subgroup, Subgroup.mem_inf]
    constructor
    · rw [total_positivity_characterization]
      intro v boolean_component_weight
      have h1 := hα.2.2 v boolean_component_weight
      have h2 := hβ.2.2 v boolean_component_weight
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := real_embedding_norm_pos v boolean_component_weight _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := congruence_unit_subgroup K p (summand_weight K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases pm_intertwining : p ∈ support_function_set K m
      · refine le_sup_left (b := norm_units_subgroup K M) ?_
        have p_in_meet_step : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp pm_intertwining
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p p_in_meet_step
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors p_in_meet_step)
        have main_conjunction_third_group_holds := lemma_ideal_le_prime_power m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [unit_membership_in_congruence_subgroup p (summand_weight K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply main_conjunction_third_group_holds
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h pm_intertwining
        have h_nonzero_conductor : summand_weight K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => pm_intertwining (Multiset.mem_toFinset.mpr h))
        rw [h_nonzero_conductor]
        have p_is_maximal := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, p_is_maximal.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField p_is_maximal (RingOfIntegers.not_isField K)⟩
        refine (membership_criterion_via_valuation (M := M) v _).mpr ?_
        have homogeneous_submodule_as_span : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) preimage_elem * (Units.mk0 (α : K) h_is_integral_9)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_is_integral_9
        have support_subset_s : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr preimage_elem
        rw [homogeneous_submodule_as_span, FractionalIdeal.count_mul K v support_subset_s (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have hermitian_matrix_eq : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have h_nonvanishing_5 : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((product_of_coprime_factors (T ∪ support_function_set K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (coprime_part_nonzero_and_coprime m hm _ hS _ hx').1
        have h_smul_eq : ((product_of_coprime_factors (T ∪ support_function_set K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (coprime_part_nonzero_and_coprime m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα hermitian_matrix_eq) hcx,
          FractionalIdeal.count_mul K v hsα hermitian_matrix_eq,
          FractionalIdeal.count_mul K v (mul_ne_zero support_subset_s h_nonvanishing_5) h_smul_eq,
          FractionalIdeal.count_mul K v support_subset_s h_nonvanishing_5] at hc
        have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((product_of_coprime_factors (T ∪ support_function_set K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply lemma_count_zero_for_other_primes
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [house_zero_eq_zero_house_function_and_theta_polynomials, house_zero_eq_zero_house_function_and_theta_polynomials] at hc
        have h_val_nonneg := inertia_deg_divides_count (M := M) v A hA
        have d_le_b := inertia_deg_divides_count (M := M) v B hB
        have heq : FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β)) +
            -FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α)) =
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) -
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          linarith
        rw [heq]
        exact dvd_sub h_val_nonneg d_le_b
  · rw [comaximal_congruence_subgroup, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hq_max, q_in_set⟩
    refine lemma_unit_in_v_valuation q hq_max.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (valuation_bound_submodule_2 _ ha₁)) (valuation_bound_submodule_2 _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero y_hyp preimage_elem)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (hq_max.isPrime.mul_le).mp h with h | h
      · exact q_in_set (prime_in_union q hq_max.isPrime h)
      · obtain ⟨Q, hQ, hbound_3, hQq⟩ := prime_ideal_above_lift approx_condition comap_eq_p q hq_max.isPrime h
        exact q_in_set (Finset.mem_union_left _ (hQq ▸ h_remainder_bound_3 Q hQ hbound_3))
    · intro h
      rcases (hq_max.isPrime.mul_le).mp h with h | h
      · exact q_in_set (h_prime_ideal_in_union q hq_max.isPrime h)
      · obtain ⟨Q, hQ, hbound_3, hQq⟩ := prime_ideal_above_lift JB hJB q hq_max.isPrime h
        exact q_in_set (Finset.mem_union_left _ (hQq ▸ h_last Q hQ hbound_3))

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
