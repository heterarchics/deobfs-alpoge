import Mathlib
import Proofs.adic_filtration_units
import Proofs.adic_cauchy_completeness
import Proofs.endo_filtration_cohomology
import Proofs.galois_filtration_step
import Proofs.galois_module_filtration_step
import Proofs.product_expansion_valuation
import Proofs.invariant_norm_product

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem galois_coherent_filtering (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ energy_vector K M v α i → y ∈ energy_vector K M v α j →
      x * y ∈ energy_vector K M v α (i + j - c))
    (j : ℤ) (hj : (c : ℤ) < j) (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) :
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ energy_vector K M v α j →
      multiplicative_action_instance K M (v.adicCompletion K) σ u = u →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ energy_vector K M v α j ∧
          p_adic_norm_formula K M (v.adicCompletion K) w = u) ∧
    (∀ u : (v.adicCompletion K ⊗[K] M)ˣ, (u : (v.adicCompletion K ⊗[K] M)) - 1 ∈ energy_vector K M v α j →
      p_adic_norm_formula K M (v.adicCompletion K) u = 1 →
        ∃ w : (v.adicCompletion K ⊗[K] M)ˣ, (w : (v.adicCompletion K ⊗[K] M)) - 1 ∈ energy_vector K M v α j ∧
          (u : (v.adicCompletion K ⊗[K] M)) * multiplicative_action_instance K M (v.adicCompletion K) σ w = w) := by
  classical
  have hM : ∀ (k : ℤ) (z w : (v.adicCompletion K ⊗[K] M)), z ∈ energy_vector K M v α k → w - 1 ∈ energy_vector K M v α j →
      z * w ∈ energy_vector K M v α k := by
    intro k z w hz hw
    have h1 : z * w = z + z * (w - 1) := by ring
    rw [h1]
    exact add_mem hz (filtration_monotone_decreasing α (show k ≤ k + j - c by omega) (hmul k j z (w - 1) hz hw))
  obtain ⟨val, complex_sign_to_zmod2⟩ : ∃ f : Additive (period_range_submodule K M v α j) → (v.adicCompletion K ⊗[K] M),
      ∀ x, f x = (((Additive.toMul x : period_range_submodule K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ) : (v.adicCompletion K ⊗[K] M)) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective val := by
    intro x y h
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2] at h
    exact Additive.toMul.injective (Subtype.ext (Units.ext h))
  have bound_add_diophantine_approximation_bounds_7 : ∀ x y, val (x + y) = val x * val y := by
    intro x y; rw [complex_sign_to_zmod2, complex_sign_to_zmod2, complex_sign_to_zmod2]; rfl
  have house_zero_eq_zero_house_function_and_theta_polynomials : val 0 = 1 := by rw [complex_sign_to_zmod2]; rfl
  have hneg : ∀ x, val (-x) * val x = 1 := by
    intro x; rw [← bound_add_diophantine_approximation_bounds_7, neg_add_cancel, house_zero_eq_zero_house_function_and_theta_polynomials]
  have val_minus_one_mem : ∀ x, val x - 1 ∈ energy_vector K M v α j := by
    intro x; rw [complex_sign_to_zmod2]; exact (unit_iff_minus_one_in_filtration α hα c hmul j hj _).1 (Additive.toMul x).2
  have main_conjunction_third_group_holds : ∀ z : (v.adicCompletion K ⊗[K] M), z - 1 ∈ energy_vector K M v α j → ∃ x, val x = z := by
    intro z hz
    have hu : IsUnit z := by simpa using one_plus_filtered_is_unit α hα c hmul j hj (z - 1) hz
    refine ⟨Additive.ofMul ⟨hu.unit, (unit_iff_minus_one_in_filtration α hα c hmul j hj _).2 ?_⟩, ?_⟩
    · rw [IsUnit.unit_spec]; exact hz
    · rw [complex_sign_to_zmod2]; exact IsUnit.unit_spec hu
  choose T hT using fun x => main_conjunction_third_group_holds (multiplicative_action_instance K M (v.adicCompletion K) σ (val x)) (by
    rw [show multiplicative_action_instance K M (v.adicCompletion K) σ (val x) - 1 = multiplicative_action_instance K M (v.adicCompletion K) σ (val x - 1) by rw [map_sub, map_one]]
    exact filtration_galois_invariance α σ j _ (val_minus_one_mem x))
  let S : AddMonoid.End (Additive (period_range_submodule K M v α j)) :=
    { toFun := T
      map_zero' := hinj (by rw [hT, house_zero_eq_zero_house_function_and_theta_polynomials, map_one])
      map_add' := fun x y => hinj (by rw [hT, bound_add_diophantine_approximation_bounds_7, bound_add_diophantine_approximation_bounds_7, hT, hT, map_mul]) }
  have hS : ∀ x, val (S x) = multiplicative_action_instance K M (v.adicCompletion K) σ (val x) := fun x => hT x
  have hSp : ∀ (k : ℕ) x, val ((S ^ k) x) = multiplicative_action_instance K M (v.adicCompletion K) (σ ^ k) (val x) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero, gl_rep_one]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', action_composition_group_action_height_bounds_2, ← ih, ← hS]
      rfl
  have mem_adjoin_inverse_eval : ∀ (m : ℕ) x, val ((∑ i ∈ Finset.range m, S ^ i) x) =
      ∏ i ∈ Finset.range m, multiplicative_action_instance K M (v.adicCompletion K) (σ ^ i) (val x) := by
    intro m
    induction m with
    | zero => intro x; rw [Finset.sum_range_zero, Finset.prod_range_zero]; exact house_zero_eq_zero_house_function_and_theta_polynomials
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ← ih, ← hSp, ← bound_add_diophantine_approximation_bounds_7]
      rfl
  have hN : ∀ x, val (shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) x) = p_adic_norm_formula K M (v.adicCompletion K) (val x) := by
    intro x
    rw [invariant_product_over_zpowers σ hσ, ← mem_adjoin_inverse_eval]
    rfl
  have hS1 : ∀ x, val (S x) - 1 = multiplicative_action_instance K M (v.adicCompletion K) σ (val x - 1) := by
    intro x; rw [hS, map_sub, map_one]
  obtain ⟨option_option_family_morphism, h_last_mul_zero⟩ : ∃ option_option_family_morphism : ℕ → AddSubgroup (Additive (period_range_submodule K M v α j)),
      ∀ r x, x ∈ option_option_family_morphism r ↔ val x - 1 ∈ energy_vector K M v α (j + r) := by
    refine ⟨fun r =>
      { carrier := {x | val x - 1 ∈ energy_vector K M v α (j + r)}
        add_mem' := fun {a b} ha hb => by
          have ha' : val a - 1 ∈ energy_vector K M v α (j + r) := ha
          have hb' : val b - 1 ∈ energy_vector K M v α (j + r) := hb
          show val (a + b) - 1 ∈ energy_vector K M v α (j + r)
          have h1 : val (a + b) - 1 = (val a - 1) * val b + (val b - 1) := by rw [bound_add_diophantine_approximation_bounds_7]; ring
          rw [h1]
          exact add_mem (hM _ _ _ ha' (val_minus_one_mem b)) hb'
        zero_mem' := by
          show val 0 - 1 ∈ energy_vector K M v α (j + r)
          rw [house_zero_eq_zero_house_function_and_theta_polynomials, sub_self]; exact zero_mem _
        neg_mem' := fun {a} ha => by
          have ha' : val a - 1 ∈ energy_vector K M v α (j + r) := ha
          show val (-a) - 1 ∈ energy_vector K M v α (j + r)
          have h1 : val (-a) - 1 = (-(val a - 1)) * val (-a) := by
            have := hneg a
            linear_combination this
          rw [h1]
          exact hM _ _ _ (neg_mem ha') (val_minus_one_mem (-a)) }, fun r x => Iff.rfl⟩
  have hcast : ∀ r : ℕ, j + ((r + 1 : ℕ) : ℤ) = j + r + 1 := by intro r; push_cast; ring
  have house_pow_le_pow_house : S ^ orderOf σ = 1 := by
    refine DFunLike.ext _ _ (fun x => hinj ?_)
    rw [hSp, pow_orderOf_eq_one, gl_rep_one]
    rfl
  have hanti : ∀ r, option_option_family_morphism (r + 1) ≤ option_option_family_morphism r := by
    intro r x hx
    rw [h_last_mul_zero] at hx ⊢
    exact filtration_monotone_decreasing α (by push_cast; omega) hx
  have htop : option_option_family_morphism 0 = ⊤ := by
    refine eq_top_iff.2 (fun x _ => ?_)
    rw [h_last_mul_zero]; simpa using val_minus_one_mem x
  have h_threshold_3 : ∀ r x, x ∈ option_option_family_morphism r → S x ∈ option_option_family_morphism r := by
    intro r x hx
    rw [h_last_mul_zero] at hx ⊢
    rw [hS1]; exact filtration_galois_invariance α σ _ _ hx
  have hsep : ∀ x, (∀ r, x ∈ option_option_family_morphism r) → x = 0 := by
    intro x hx
    apply hinj
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    refine sub_eq_zero.1 (filtration_separates_points α hα _ (fun k => ?_))
    rcases le_or_gt k j with hk | hk
    · have := (h_last_mul_zero 0 x).1 (hx 0)
      simp only [Nat.cast_zero, add_zero] at this
      exact filtration_monotone_decreasing α hk this
    · have := (h_last_mul_zero (k - j).toNat x).1 (hx _)
      rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  have hcomp : ∀ y : ℕ → Additive (period_range_submodule K M v α j), (∀ r, y r ∈ option_option_family_morphism r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ option_option_family_morphism r := by
    intro y hy
    obtain ⟨s, hs⟩ := tensor_adic_cauchy_completeness α hα j (fun r => val (∑ i ∈ Finset.range r, y i)) (fun r => by
      show val (∑ i ∈ Finset.range (r + 1), y i) - val (∑ i ∈ Finset.range r, y i) ∈ _
      rw [Finset.sum_range_succ, bound_add_diophantine_approximation_bounds_7]
      have h1 : val (∑ i ∈ Finset.range r, y i) * val (y r) - val (∑ i ∈ Finset.range r, y i) =
          (val (y r) - 1) * val (∑ i ∈ Finset.range r, y i) := by ring
      rw [h1]
      exact hM _ _ _ ((h_last_mul_zero r _).1 (hy r)) (val_minus_one_mem _))
    have hs0 : s - 1 ∈ energy_vector K M v α j := by
      have := hs 0
      simpa [Finset.sum_range_zero, house_zero_eq_zero_house_function_and_theta_polynomials] using this
    obtain ⟨sum_x_coords, hsx⟩ := main_conjunction_third_group_holds s hs0
    refine ⟨sum_x_coords, fun r => ?_⟩
    rw [h_last_mul_zero, sub_eq_add_neg sum_x_coords, bound_add_diophantine_approximation_bounds_7, hsx]
    have hq := hneg (∑ i ∈ Finset.range r, y i)
    have h1 : s * val (-∑ i ∈ Finset.range r, y i) - 1 =
        (s - val (∑ i ∈ Finset.range r, y i)) * val (-∑ i ∈ Finset.range r, y i) := by
      linear_combination hq
    rw [h1]
    exact hM _ _ _ (hs r) (val_minus_one_mem _)
  have one_minus_s_apply : ∀ y, (1 - S) y = y - S y := fun y => rfl
  have g_at_base : ∀ r x, x ∈ option_option_family_morphism r → S x - x ∈ option_option_family_morphism (r + 1) →
      ∃ y ∈ option_option_family_morphism r, x - shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) y ∈ option_option_family_morphism (r + 1) := by
    intro r x hx h_val_ge_one
    rw [h_last_mul_zero] at hx h_val_ge_one
    rw [hcast] at h_val_ge_one
    have hi : (c : ℤ) < j + r := by omega
    have hq := hneg x
    have h2 : multiplicative_action_instance K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) ∈ energy_vector K M v α (j + r + 1) := by
      rw [sub_eq_add_neg (S x), bound_add_diophantine_approximation_bounds_7, hS] at h_val_ge_one
      have h1 : multiplicative_action_instance K M (v.adicCompletion K) σ (val x - 1) - (val x - 1) =
          (multiplicative_action_instance K M (v.adicCompletion K) σ (val x) * val (-x) - 1) * val x := by
        rw [map_sub, map_one]; linear_combination (-(multiplicative_action_instance K M (v.adicCompletion K) σ (val x))) * hq
      rw [h1]; exact hM _ _ _ h_val_ge_one (val_minus_one_mem x)
    obtain ⟨b, hb, hab⟩ := galois_coherence_step α hα σ hσ (j + r) (val x - 1) hx h2
    have hbj : b ∈ energy_vector K M v α j := filtration_monotone_decreasing α (by omega) hb
    obtain ⟨y, hy⟩ := main_conjunction_third_group_holds (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [h_last_mul_zero, hy]; simpa using hb
    · rw [h_last_mul_zero, hcast, sub_eq_add_neg x, bound_add_diophantine_approximation_bounds_7]
      have hq' := hneg (shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) y)
      rw [hN, hy] at hq'
      have hc := linear_approximation_valuation α c hmul (j + r) hi b hb
      have h1 : val x * val (-shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) y) - 1 =
          ((val x - 1 - ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ b) -
            (p_adic_norm_formula K M (v.adicCompletion K) (1 + b) - (1 + ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ b))) *
            val (-shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) y) := by
        linear_combination hq'
      rw [h1]
      exact hM _ _ _ (sub_mem hab hc) (val_minus_one_mem _)
  have g1 : ∀ r x, x ∈ option_option_family_morphism r → shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) x ∈ option_option_family_morphism (r + 1) →
      ∃ y ∈ option_option_family_morphism r, x - (y - S y) ∈ option_option_family_morphism (r + 1) := by
    intro r x hx h_descent_approx
    rw [h_last_mul_zero] at hx h_descent_approx
    rw [hcast, hN] at h_descent_approx
    have hi : (c : ℤ) < j + r := by omega
    have hc := linear_approximation_valuation α c hmul (j + r) hi (val x - 1) hx
    rw [add_sub_cancel] at hc
    have pred_trace : ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ (val x - 1) ∈ energy_vector K M v α (j + r + 1) := by
      have h1 : ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ (val x - 1) = (p_adic_norm_formula K M (v.adicCompletion K) (val x) - 1) -
          (p_adic_norm_formula K M (v.adicCompletion K) (val x) - (1 + ∑ τ : Gal(M/K), multiplicative_action_instance K M (v.adicCompletion K) τ (val x - 1))) := by ring
      rw [h1]; exact sub_mem h_descent_approx hc
    obtain ⟨b, hb, hab⟩ := galois_module_step α hα σ hσ (j + r) (val x - 1) hx pred_trace
    have hbj : b ∈ energy_vector K M v α j := filtration_monotone_decreasing α (by omega) hb
    obtain ⟨y, hy⟩ := main_conjunction_third_group_holds (1 + b) (by simpa using hbj)
    refine ⟨y, ?_, ?_⟩
    · rw [h_last_mul_zero, hy]; simpa using hb
    · rw [h_last_mul_zero, hcast, show x - (y - S y) = x + S y + -y by abel, bound_add_diophantine_approximation_bounds_7, bound_add_diophantine_approximation_bounds_7, hS, hy]
      have hq := hneg y
      rw [hy] at hq
      have decomp_partition : multiplicative_action_instance K M (v.adicCompletion K) σ b ∈ energy_vector K M v α (j + r) := filtration_galois_invariance α σ _ _ hb
      have H_product_rule : (val x - 1) * multiplicative_action_instance K M (v.adicCompletion K) σ b ∈ energy_vector K M v α (j + r + 1) :=
        filtration_monotone_decreasing α (by omega) (hmul _ _ _ _ hx decomp_partition)
      have h1 : val x * multiplicative_action_instance K M (v.adicCompletion K) σ (1 + b) * val (-y) - 1 =
          ((val x - 1 - (b - multiplicative_action_instance K M (v.adicCompletion K) σ b)) + (val x - 1) * multiplicative_action_instance K M (v.adicCompletion K) σ b) * val (-y) := by
        rw [map_add, map_one]; linear_combination hq
      rw [h1]
      exact hM _ _ _ (add_mem hab H_product_rule) (val_minus_one_mem _)
  have hH := cohomology_triviality_under_abelian_filtration S (orderOf σ) house_pow_le_pow_house option_option_family_morphism hanti htop h_threshold_3 hsep hcomp g_at_base g1
  have uniqueness_implies_approximation : ∀ x, S x = x → ∃ y, shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) y = x := by
    intro x hx
    have hx' : x ∈ (1 - S).ker := by
      show (1 - S) x = 0
      rw [one_minus_s_apply, hx, sub_self]
    have hsub : Subsingleton (shift_operator_exact_sequences.quotient_ker_one_minus_sigma_mod_range S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.1).1
    have h0 : ((⟨x, hx'⟩ : (1 - S).ker) :
        (1 - S).ker ⧸ (shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ)).range.addSubgroupOf (1 - S).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact AddMonoidHom.mem_range.1 h0
  have cross_product_proportionality : ∀ x, shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) x = 0 → ∃ y, y - S y = x := by
    intro x hx
    have hx' : x ∈ (shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ)).ker := by
      show shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ) x = 0
      exact hx
    have hsub : Subsingleton (shift_operator_exact_sequences.quotient_ker_sum_mod_range_one_minus_sigma S (orderOf σ)) := (Nat.card_eq_one_iff_unique.mp hH.2).1
    have h0 : ((⟨x, hx'⟩ : (shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ)).ker) :
        (shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ)).ker ⧸ (1 - S).range.addSubgroupOf (shift_operator_exact_sequences.sum_of_iterated_endomorphism S (orderOf σ)).ker) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 h0
    exact ⟨y, by rw [← one_minus_s_apply]; exact hy⟩
  refine ⟨fun u hu hfix => ?_, fun u hu h_red => ?_⟩
  · obtain ⟨x, hx⟩ := main_conjunction_third_group_holds u hu
    obtain ⟨y, hy⟩ := uniqueness_implies_approximation x (hinj (by rw [hS, hx]; exact hfix))
    refine ⟨((Additive.toMul y : period_range_submodule K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← complex_sign_to_zmod2]; exact val_minus_one_mem y, ?_⟩
    rw [← complex_sign_to_zmod2, ← hN, hy, hx]
  · obtain ⟨x, hx⟩ := main_conjunction_third_group_holds u hu
    obtain ⟨y, hy⟩ := cross_product_proportionality x (hinj (by rw [hN, hx, house_zero_eq_zero_house_function_and_theta_polynomials]; exact h_red))
    refine ⟨((Additive.toMul y : period_range_submodule K M v α j) : (v.adicCompletion K ⊗[K] M)ˣ), by rw [← complex_sign_to_zmod2]; exact val_minus_one_mem y, ?_⟩
    rw [← complex_sign_to_zmod2, ← hx, ← hS, ← bound_add_diophantine_approximation_bounds_7, ← hy, sub_add_cancel]


end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
