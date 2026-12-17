import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.artin_l_function_characters
import Proofs.hecke_artin_equivalence
import Proofs.maximal_ideal_finset
import Proofs.ideal_root_of_unity_bound
import Proofs.cyclotomic_ideal_bound
import Proofs.ideal_index_bound
import Proofs.norm_product_degree_power
import Proofs.join_meet_index_identity
import Proofs.ideal_primitive_roots
import Proofs.primitive_root_complex_place
import Proofs.galois_extension_units
import Proofs.galois_group_cyclic_abelian
import Proofs.unramified_galois_condition
import Proofs.root_of_unity_galois
import Proofs.ideal_multiplicative_map
import Proofs.ideal_factorization_characters
import Proofs.galois_character_frobenius
import Proofs.character_group_surjectivity
import Proofs.ideal_join_index_nonzero
import Proofs.abelian_l_function_frobenius
import Proofs.coset_index_cardinality

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem maximal_ideal_ne_bot_galois_divisor_group (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

omit [NumberField K] in
private theorem prod_maximal_ideals_divides_iff_mem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (q : Ideal (𝓞 K)) (hq : q.IsMaximal) : (∏ p ∈ S, p) ≤ q ↔ q ∈ S := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.prod_le hq.isPrime).mp h
    rwa [← (hS p hp).eq_of_le hq.ne_top hpq]
  · intro h
    exact (Ideal.IsPrime.prod_le hq.isPrime).mpr ⟨q, h, le_rfl⟩

private theorem prod_maximal_ideals_ne_bot (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    (∏ p ∈ S, p) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  rw [Ideal.zero_eq_bot]
  exact maximal_ideal_ne_bot_galois_divisor_group p (hS p hp)

private theorem index_bound_with_valuation {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hSn : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S)
    (hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K) (k : ℕ)
    (hk : ∀ p ∈ S, artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := by
  calc (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k).index
      ≤ ∏ p ∈ S, (nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k).index := ideal_index_product_bound n S hS k
    _ ≤ ∏ p ∈ S, n ^ 2 * Ideal.absNorm p ^ artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p :=
        Finset.prod_le_prod fun p hp => (cyclotomic_ideal_index_bound hn hζ p (hS p hp) k (hk p hp)).2
    _ = n ^ (2 * (S.card + nrComplexPlaces K)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, product_abs_norm_equals_n_power_degree n hn.ne' S hS hSn,
          hrank, ← pow_mul, ← pow_add, mul_add]

theorem existence_galois_extension_with_character {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (c : HeckeCharacter K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1)
    (T_ge_ten_pow_eight : Finset (Ideal (𝓞 K)))
    (valuation_subring_integral : ∀ q ∈ T_ge_ten_pow_eight, q.IsMaximal ∧ (n : 𝓞 K) ∉ q ∧ ¬ c.modulus ≤ q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        (∀ q ∈ T_ge_ten_pow_eight, ¬ a ≤ q) ∧ ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ artin_l_frobenius.has_ramification_above K L p ∧ c.toFun p = ψ (artin_l_frobenius.up_one_order_equiv K L p) := by
  classical
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  have hcx : ∀ v : InfinitePlace K, v.IsComplex := primitive_root_implies_complex_place_congruence_subgroups_and_frobenius hn hζ
  have hemp : ∀ A : Finset {v : InfinitePlace K // v.IsReal}, A = ∅ := by
    intro A
    ext v
    exact iff_of_false (fun _ => not_isReal_iff_isComplex.mpr (hcx v.1) v.2)
      (Finset.notMem_empty v)
  have hr1 : nrRealPlaces K = 0 := by
    rw [nrRealPlaces, Fintype.card_eq_zero_iff]
    exact ⟨fun v => not_isReal_iff_isComplex.mpr (hcx v.1) v.2⟩
  have hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K := by
    have := card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨S, h_maximal_indep, local_smoothness, hSn, st_nonneg, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := exists_maximal_ideal_finset c.modulus c.modulus_ne_bot n (by omega) T_ge_ten_pow_eight
    (fun q hq => ⟨(valuation_subring_integral q hq).2.1, (valuation_subring_integral q hq).2.2⟩)
  obtain ⟨k₁, h_k1_def⟩ : ∃ k₁, k₁ = 1 + 2 * ∑ p ∈ S, artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p :=
    ⟨_, rfl⟩
  have hk₁ : ∀ k, k₁ ≤ k → ∀ p ∈ S, 2 * artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p < k := by
    intro k hk p hp
    have := Finset.single_le_sum (f := fun p => artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hsub : ∀ k, k₁ ≤ k → (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k).subgroupOf (artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S) =
      (nth_power_subgroup K n).subgroupOf (artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S) := by
    intro k hk
    have hC := ideal_inf_sup_le_principal hn hζ S h_maximal_indep nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hSn k (hk₁ k hk)
    ext x
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun h => hC (Subgroup.mem_inf.mpr ⟨x.2, h⟩), fun h => Subgroup.mem_sup_left h⟩
  have h_eval_bound_3 : ∀ k, k₁ ≤ k → (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k).index ≠ 0 := fun k hk =>
    ideal_join_index_nonzero quadratic_form_real_part_nonnegativity hζ S h_maximal_indep k (fun p hp => by have := hk₁ k hk p hp; omega)
  have height_bound : ∀ k, k₁ ≤ k →
      (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := fun k hk =>
    index_bound_with_valuation quadratic_form_real_part_nonnegativity hζ S h_maximal_indep hSn hrank k (fun p hp => by have := hk₁ k hk p hp; omega)
  have hsplit : ∀ k, k₁ ≤ k → (combined_subgroup K n S k).index *
      ((nth_power_subgroup K n).subgroupOf (artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S)).index =
        (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k).index := by
    intro k hk
    rw [← hsub k hk]
    exact join_meet_index_identity _ _
  have hfin : ((nth_power_subgroup K n).subgroupOf (artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S)).index ≠ 0 := by
    intro h0
    have h := hsplit k₁ le_rfl
    rw [h0, mul_zero] at h
    exact h_eval_bound_3 k₁ le_rfl h.symm
  obtain ⟨F, h_card_le_g, h_main_8, h_f_exists⟩ := primitive_root_units_existence hn hζ S h_maximal_indep
  have ideal_restriction_norm_bound : n ^ (S.card + nrComplexPlaces K) ≤
      ((nth_power_subgroup K n).subgroupOf (artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S)).index :=
    h_card_le_g.trans (finset_card_le_coset_index _ _ hfin F h_main_8 h_f_exists)
  obtain ⟨G₀, h_g0_exists, h_third_component_7⟩ :=
    exists_finset_achieving_coset_index (nth_power_subgroup K n) (artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S) hfin
  obtain ⟨L, fL, place_ideal, place_ideal_prop, galois_extension_unit, h_last_component_10⟩ := exists_galois_extension_with_units quadratic_form_real_part_nonnegativity hζ G₀
  obtain ⟨hab, house_pow_le_pow_house⟩ := galois_group_cyclic_and_abelian quadratic_form_real_part_nonnegativity hζ h_last_component_10
  have h_unramified_in : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ∉ S → ¬ artin_l_frobenius.has_ramification_above K L p := by
    intro p hp hpS
    refine not_ramified_under_galois_condition quadratic_form_real_part_nonnegativity hζ h_last_component_10 p hp (fun h => hpS (hSn p hp h)) ?_
    intro u hu
    have := h_g0_exists u hu
    simp only [artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup, Subgroup.mem_iInf] at this
    exact this p ⟨hp, hpS⟩
  have total_coeff_degree : n ^ (S.card + nrComplexPlaces K) ≤ Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank]
    refine ideal_restriction_norm_bound.trans ?_
    rw [← h_third_component_7]
    exact card_char_group_le_finrank quadratic_form_real_part_nonnegativity hζ h_last_component_10
  have char_bound : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p : Ideal (𝓞 K), p.IsMaximal →
      (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).modulus ≤ p → p ∈ S := by
    intro χ p hp hle
    by_contra hpS
    exact h_unramified_in p hp hpS (abelian_galois_char_modulus_bound hab χ p hp hle)
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + ∑ p ∈ S, artin_l_frobenius.congruence_subgroups_units.summand_weight K c.modulus p +
      ∑ p ∈ S, ∑ χ ∈ smooth_sum_bound_property.all_characters_finset K L, artin_l_frobenius.congruence_subgroups_units.summand_weight K (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).modulus p :=
    ⟨_, rfl⟩
  have k_le_k1 : k₁ ≤ k := by omega
  have orthogonality_condition : ∀ p ∈ S, artin_l_frobenius.congruence_subgroups_units.summand_weight K c.modulus p ≤ k := by
    intro p hp
    have := Finset.single_le_sum (f := fun p => artin_l_frobenius.congruence_subgroups_units.summand_weight K c.modulus p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have char_bound_on_s : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p ∈ S,
      artin_l_frobenius.congruence_subgroups_units.summand_weight K (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).modulus p ≤ k := by
    intro χ p hp
    have hχ : χ ∈ smooth_sum_bound_property.all_characters_finset K L := by simp [smooth_sum_bound_property.all_characters_finset]
    have h1 := Finset.single_le_sum
      (f := fun χ => artin_l_frobenius.congruence_subgroups_units.summand_weight K (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).modulus p)
      (fun _ _ => Nat.zero_le _) hχ
    have h2 := Finset.single_le_sum (f := fun p => ∑ χ ∈ smooth_sum_bound_property.all_characters_finset K L,
      artin_l_frobenius.congruence_subgroups_units.summand_weight K (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).modulus p) (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨ρ, hρ, -⟩ := multiplicative_map_on_ideals n S k h_maximal_indep nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_q_ne_bot : (combined_subgroup K n S k).index ≠ 0 := by
    intro h0
    have h := hsplit k k_le_k1
    rw [h0, zero_mul] at h
    exact h_eval_bound_3 k k_le_k1 h.symm
  have prime_le_pb : (combined_subgroup K n S k).index ≤ n ^ (S.card + nrComplexPlaces K) := by
    have h := hsplit k k_le_k1
    have h2 := height_bound k k_le_k1
    have hpos : 0 < n ^ (S.card + nrComplexPlaces K) := pow_pos quadratic_form_real_part_nonnegativity _
    have h3 : (combined_subgroup K n S k).index * n ^ (S.card + nrComplexPlaces K) ≤
        n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
      calc (combined_subgroup K n S k).index * n ^ (S.card + nrComplexPlaces K)
          ≤ (combined_subgroup K n S k).index * ((nth_power_subgroup K n).subgroupOf (artin_l_frobenius.congruence_subgroups_units.comaximal_congruence_subgroup K S)).index :=
            Nat.mul_le_mul_left _ ideal_restriction_norm_bound
        _ = (nth_power_subgroup K n ⊔ congruence_subgroup_intersection K S k).index := h
        _ ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := h2
        _ = n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
            rw [← pow_add, two_mul]
    exact Nat.le_of_mul_le_mul_right h3 hpos
  have : Finite (Kˣ ⧸ combined_subgroup K n S k) := Nat.finite_of_card_ne_zero h_q_ne_bot
  have h_card_bound_20 : Nat.card (Kˣ ⧸ combined_subgroup K n S k) ≤ Nat.card Gal(L/K) := prime_le_pb.trans total_coeff_degree
  obtain ⟨n_dim, h_continuous_theta⟩ := existence_of_character_extension_congruence_subgroups_and_frobenius n S k h_maximal_indep nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c (hemp _) local_smoothness orthogonality_condition hc
  have hΘ : ∀ χ : Gal(L/K) →* ℂˣ, ∃ θ : Kˣ ⧸ combined_subgroup K n S k →* ℂˣ,
      ∀ ρ' : Ideal (𝓞 K) → Kˣ ⧸ combined_subgroup K n S k, consistent_quotient_map K n S k ρ' → ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        ideal_not_contained_in_finset K S I → (θ (ρ' I) : ℂ) = (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).toFun I :=
    fun χ => existence_of_character_extension_congruence_subgroups_and_frobenius n S k h_maximal_indep nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ (hemp _) (char_bound χ) (char_bound_on_s χ)
      (fun I hI hcop => character_value_order_divides_n house_pow_le_pow_house χ I hI hcop)
  choose Θ hΘ using hΘ
  have hpS : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (∏ q ∈ S, q) ≤ p →
      p ∉ S ∧ ideal_not_contained_in_finset K S p ∧ p ≠ ⊥ := by
    intro p hp hpa
    have hnS : p ∉ S := fun h => hpa ((prod_maximal_ideals_divides_iff_mem S h_maximal_indep p hp).mpr h)
    refine ⟨hnS, fun q hq hle => hnS ?_, maximal_ideal_ne_bot_galois_divisor_group p hp⟩
    rwa [hp.eq_of_le (h_maximal_indep q hq).ne_top hle]
  have hinj : Function.Injective Θ := by
    intro χ χ' hχ
    refine galois_character_determination hab χ χ' (∏ q ∈ S, q) (prod_maximal_ideals_ne_bot S h_maximal_indep) ?_
    intro p hp hpa h_diff_det_hyp
    obtain ⟨-, hpr, hpb⟩ := hpS p hp hpa
    apply Units.ext
    rw [← abelian_l_function_frobenius hab χ p hp h_diff_det_hyp,
      ← abelian_l_function_frobenius hab χ' p hp h_diff_det_hyp, ← hΘ χ ρ hρ p hpb hpr,
      ← hΘ χ' ρ hρ p hpb hpr, hχ]
  obtain ⟨ψ, hψ⟩ := injective_char_map_surjective hab Θ hinj h_card_bound_20 n_dim
  refine ⟨L, fL, place_ideal, place_ideal_prop, galois_extension_unit, hab, ψ, ∏ q ∈ S, q, prod_maximal_ideals_ne_bot S h_maximal_indep, ?_, ?_⟩
  · intro q hq hle
    exact st_nonneg q hq ((prod_maximal_ideals_divides_iff_mem S h_maximal_indep q (valuation_subring_integral q hq).1).mp hle)
  · intro p hp hpa
    obtain ⟨hnS, hpr, hpb⟩ := hpS p hp hpa
    have h_diff_det_hyp := h_unramified_in p hp hnS
    refine ⟨h_diff_det_hyp, ?_⟩
    rw [← h_continuous_theta ρ hρ p hpb hpr, ← hψ, hΘ ψ ρ hρ p hpb hpr,
      abelian_l_function_frobenius hab ψ p hp h_diff_det_hyp]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
