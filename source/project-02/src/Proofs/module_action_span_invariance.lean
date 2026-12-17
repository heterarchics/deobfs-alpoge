import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace module_action_span_invariance

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

theorem module_map_invariance {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (β : S.dependent_pair_type) : M.computable_with_exp_bound (S.H_dominates_image β) = M.computable_with_exp_bound β := by
  ext a
  simp only [reduction_problem_data.computable_with_exp_bound, reduction_problem_data.Over, Set.mem_ofPred_eq, S.involution_is_identity]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem action_membership_equiv {S : galois_frame_structure L} (β : S.dependent_pair_type) : S.H_dominates_image β ∈ S.count_in_N ↔ β ∈ S.count_in_N := by
  simp only [galois_frame_structure.count_in_N, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.involution_is_identity]
  exact ne_comm

theorem action_finset_membership_equiv {S : galois_frame_structure L} (P : Finset S.dependent_pair_type) (β : S.dependent_pair_type) :
    (S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P) ↔ (β ∈ P ∨ S.H_dominates_image β ∈ P) := by
  rw [S.involution_is_identity, or_comm]

theorem span_invariance_under_scaling {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) {g h q : W} {k r : F}
    (hk : k ∈ V) (hk' : k⁻¹ ∈ V) (transition_matrix_existence : k ≠ 0) (hr : r ∈ V) (e : h = k • (r • g + q)) :
    Submodule.span V ({g, h} : Set W) = Submodule.span V {q, g} := by
  have hq : q = k⁻¹ • h - r • g := by
    rw [e, smul_smul, inv_mul_cancel₀ transition_matrix_existence, one_smul, add_sub_cancel_left]
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (by simp),
      Set.singleton_subset_iff.2 ?_⟩)
    rw [e]
    exact valuation_ring_smul_mem hk (add_mem (valuation_ring_smul_mem hr (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_,
      Set.singleton_subset_iff.2 (Submodule.subset_span (by simp))⟩)
    rw [hq]
    exact sub_mem (valuation_ring_smul_mem hk' (Submodule.subset_span (by simp)))
      (valuation_ring_smul_mem hr (Submodule.subset_span (by simp)))

theorem span_scaled_basis_image {ρ : ℕ} {b : Valuation Ω ℝ≥0} {d : Finset (ExtData Ω F ρ)} (V : ValuationSubring F)
    (hV : adjoin_simple_condition b V) (hc : ∀ i ∈ d, i.c = 1)
    (transcendence_linear_dependence_from_unique_derivation : (e_image_finset d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)) (kernel_nonzero : d.Nonempty) (u : F) :
    Submodule.span V ((fun e => u • up F e) '' bounded_degree_set b d) =
      Submodule.span V ((u • ·) '' Set.range fun j : Fin ρ => ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  have sieve_exists : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ bounded_degree_set b d := fun j i hi => by
    rw [hc i hi, one_smul]
    exact Submodule.subset_span (by rw [transcendence_linear_dependence_from_unique_derivation]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hint : ∀ v ∈ bounded_degree_set b d, ∀ j, b (v j) ≤ 1 := by
    intro v frame_derivative_formula j
    obtain ⟨i, hi⟩ := kernel_nonzero
    have hv' := frame_derivative_formula i hi
    rw [hc i hi, one_smul] at hv'
    clear frame_derivative_formula
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rw [transcendence_linear_dependence_from_unique_derivation] at hx
      rcases hx with rfl | ⟨k, rfl⟩
      · simp
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
    | zero => simp
    | add x y _ _ hx hy => exact (b.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      change b (a * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' ((Valuation.mem_integer_iff _ _).1 a.2) hx
  have bound_monotone_exponent : ∀ e : Fin ρ → Ω, up F e = ∑ j, algebraMap Ω F (e j) • ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro e
    refine Prod.ext (funext fun k => ?_) ?_ <;>
      simp [up, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
  have h_up_single : ∀ j, up F (Pi.single j (1 : Ω)) = ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro j
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases h : k = j
      · subst h; simp [up]
      · simp [up, h]
    · simp [up]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only
    rw [bound_monotone_exponent e, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact valuation_ring_smul_mem (hV _ (hint e he j)) (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, sieve_exists j, by simp only [h_up_single]⟩

theorem frame_vector_transformation_law {S : galois_frame_structure L} {ρ : ℕ} (X : Frame Ω F) (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type)
    (lam : S.dependent_pair_type → Fin ρ → F) (io : S.dependent_pair_type → Fin ρ) (β : S.dependent_pair_type) (u : F)
    (h_level_relation : ∀ j, lam (S.H_dominates_image β) j = lam β j +
      if (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.H_dominates_image β)) else 0)
    (hx : par_or_unit M P β ≠ 0) (hy : par_or_unit M P (S.H_dominates_image β) ≠ 0) (hg : M.gen X β ≠ 0) (hg' : M.gen X (S.H_dominates_image β) ≠ 0) :
    u • scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam (S.H_dominates_image β) = (M.gen X β / M.gen X (S.H_dominates_image β)) •
      ((par_or_unit M P (S.H_dominates_image β) / par_or_unit M P β) • (u • scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam β) +
        (u / par_or_unit M P β) • up F (if β ∈ P ∨ S.H_dominates_image β ∈ P then Pi.single (io β) (1 : Ω) else 0)) := by
  by_cases hc : β ∈ P ∨ S.H_dominates_image β ∈ P
  · have e1 : par_or_unit M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
    have e2 : par_or_unit M P (S.H_dominates_image β) = M.par (S.H_dominates_image β) := ite_eq_left_of_eq_true _ _ (eq_true ((action_finset_membership_equiv P β).2 hc))
    rw [e1] at hx ⊢
    rw [e2] at hy ⊢
    refine Prod.ext (funext fun j => ?_) ?_
    · by_cases hj : j = io β
      · subst hj
        simp [scaled_lift_vector_extended_scheme_cofinal_bounds, up, h_level_relation, hc, e1, e2]
        field_simp
      · simp [scaled_lift_vector_extended_scheme_cofinal_bounds, up, h_level_relation, hc, hj, e1, e2]
        field_simp
    · simp [scaled_lift_vector_extended_scheme_cofinal_bounds, up, e1, e2]
      field_simp
  · have e1 : par_or_unit M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
    have e2 : par_or_unit M P (S.H_dominates_image β) = 1 := ite_eq_right_of_eq_false _ _ (eq_false (mt (action_finset_membership_equiv P β).1 hc))
    rw [e1, e2]
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [scaled_lift_vector_extended_scheme_cofinal_bounds, up, h_level_relation, hc, e1, e2]
      field_simp
    · simp [scaled_lift_vector_extended_scheme_cofinal_bounds, up, e1, e2]
      field_simp

theorem val_one_eq {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a x g l : Γ) (hg : g ≠ 0) :
    (a * (x / g)) ^ 3 * (l * g ^ 3) = (x * a) ^ 3 * l := by
  rw [mul_pow, div_pow, mul_pow]
  calc a ^ 3 * (x ^ 3 / g ^ 3) * (l * g ^ 3) = a ^ 3 * (x ^ 3 / g ^ 3 * g ^ 3) * l := by ac_rfl
    _ = (x ^ 3 * a ^ 3) * l := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hg), mul_comm (a ^ 3)]

end module_action_span_invariance

theorem valuation_bound_implication_d : prop_implication_c_extended_scheme_cofinal_bounds := by
  intro k valuation_extension_property_via_adjoin hC L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV
  have infimum_related_value := hP.model
  obtain ⟨i₀, hi₀, -⟩ := hd.base
  have key : ∀ β, (∀ a ∈ M.computable_with_exp_bound β, a ∈ V) → par_or_unit M P (S.H_dominates_image β) / par_or_unit M P β ∈ V → approximation_conditions_one_point_action_gl_transform t E b.1 d V := by
    intro β hO hr
    have h_comap_bound : ∀ a ∈ M.computable_with_exp_bound (S.H_dominates_image β), a ∈ V := by
      rw [module_action_span_invariance.module_map_invariance]
      exact hO
    have hcan := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hO
    have h_dominates_image := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP (S.H_dominates_image β) V h_comap_bound
    have h_const_apply : max 1 (V.valuation (algebraMap Ω F t)) ^ E.k ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hl : E.l.sup V.valuation ≠ 0 := fun h => h_const_apply (by rw [← hcan, h, zero_mul])
    have cons_le_sum_pairs : V.valuation (M.gen E.X β) ≠ 0 := fun h => h_const_apply (by rw [← hcan, h]; simp)
    have h_map_ne_zero_11 : V.valuation (M.gen E.X (S.H_dominates_image β)) ≠ 0 := fun h => h_const_apply (by rw [← h_dominates_image, h]; simp)
    have h_index_prop : V.valuation (M.gen E.X β) = V.valuation (M.gen E.X (S.H_dominates_image β)) :=
      (pow_left_inj₀ zero_le zero_le three_ne_zero).1 (mul_left_cancel₀ hl (hcan.trans h_dominates_image.symm))
    have hg0 : M.gen E.X β ≠ 0 := fun h => cons_le_sum_pairs (by rw [h, map_zero])
    have gcd_ne_zero : M.gen E.X (S.H_dominates_image β) ≠ 0 := fun h => h_map_ne_zero_11 (by rw [h, map_zero])
    have hk : V.valuation (M.gen E.X β / M.gen E.X (S.H_dominates_image β)) = 1 := by
      rw [map_div₀, h_index_prop, div_self h_map_ne_zero_11]
    have gen_ratio_in_v : M.gen E.X β / M.gen E.X (S.H_dominates_image β) ∈ V := (V.valuation_le_one_iff _).1 hk.le
    have h_inv_in_v : (M.gen E.X β / M.gen E.X (S.H_dominates_image β))⁻¹ ∈ V :=
      (V.valuation_le_one_iff _).1 (by rw [map_inv₀, hk, inv_one])
    have hxy : par_or_unit M P β ≠ 0 ∧ par_or_unit M P (S.H_dominates_image β) ≠ 0 := by
      by_cases hc : β ∈ P ∨ S.H_dominates_image β ∈ P
      · have hn : β ∈ S.count_in_N :=
          hc.elim (fun h => hP.sub h) fun h => (module_action_span_invariance.action_membership_equiv β).1 (hP.sub h)
        obtain ⟨c₀, hc₀, -, he⟩ := (infimum_related_value.par β).2.2 hn
        have hpp : M.par β * M.par (S.H_dominates_image β) ≠ 0 := by
          rw [he]
          exact (map_ne_zero _).2 hc₀
        have e1 : par_or_unit M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
        have e2 : par_or_unit M P (S.H_dominates_image β) = M.par (S.H_dominates_image β) :=
          ite_eq_left_of_eq_true _ _ (eq_true ((module_action_span_invariance.action_finset_membership_equiv P β).2 hc))
        rw [e1, e2]
        exact ⟨left_ne_zero_of_mul hpp, right_ne_zero_of_mul hpp⟩
      · have e1 : par_or_unit M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
        have e2 : par_or_unit M P (S.H_dominates_image β) = 1 :=
          ite_eq_right_of_eq_false _ _ (eq_false (mt (module_action_span_invariance.action_finset_membership_equiv P β).1 hc))
        rw [e1, e2]
        exact ⟨one_ne_zero, one_ne_zero⟩
    have hxV : par_or_unit M P β ∈ V := by
      unfold par_or_unit
      split_ifs
      · exact hO _ (infimum_related_value.par β).1
      · exact V.one_mem
    have hrel := module_action_span_invariance.frame_vector_transformation_law E.X M P lam io β (G β) (hF.iterated_99_composition β) hxy.1 hxy.2 hg0 gcd_ne_zero
    have hball : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ bounded_degree_set b.1 d := fun j i hi => by
      rw [hd.analytic_factorization_through_s.1 i hi, one_smul]
      exact Submodule.subset_span (by rw [hd.analytic_factorization_through_s.2]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine ⟨G β, par_or_unit M P β, (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β).2, hG.eval_term.ne β, hxy.1, ?_, (hd.size β V hO).symm,
      hxV, ⟨if β ∈ P ∨ S.H_dominates_image β ∈ P then Pi.single (io β) 1 else 0, ?_, ?_, (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β).1, ?_⟩, ?_⟩
    · simp only [scaled_lift_vector_extended_scheme_cofinal_bounds, Prod.smul_snd, smul_eq_mul, mul_one]
      exact mul_ne_zero (hG.eval_term.ne β) (div_ne_zero hxy.1 hg0)
    · split_ifs
      · exact hball _
      · intro i _
        rw [smul_zero]
        exact zero_mem _
    · refine ⟨if β ∈ P ∨ S.H_dominates_image β ∈ P then 1 else 0, Pi.single (io β) 1,
        by rw [hd.analytic_factorization_through_s.2]; exact Set.mem_insert_of_mem _ ⟨io β, rfl⟩, ?_⟩
      split_ifs <;> simp
    · change energy_vector (g_image_finset d) V = _
      rw [hd.span β V hO, Set.image_union, Submodule.span_union, Submodule.span_union,
        module_action_span_invariance.span_scaled_basis_image V hV hd.analytic_factorization_through_s.1 hd.analytic_factorization_through_s.2 ⟨i₀, hi₀⟩ (G β), Set.image_insert_eq, Set.image_singleton,
        Prod.mk.eta, module_action_span_invariance.span_invariance_under_scaling V gen_ratio_in_v h_inv_in_v (div_ne_zero hg0 gcd_ne_zero) hr hrel]
    · simp only [scaled_lift_vector_extended_scheme_cofinal_bounds, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [level_weight, ← hcan, map_mul, map_mul, map_div₀]
      exact module_action_span_invariance.val_one_eq _ _ _ _ cons_le_sum_pairs
  obtain ⟨β, hβ⟩ := valuation_extension_property_via_adjoin.centre L Ω F t hB E.X b S M infimum_related_value.pre V hV
  rcases V.mem_or_inv_mem (par_or_unit M P (S.H_dominates_image β) / par_or_unit M P β) with h | h
  · exact key β hβ h
  · refine key (S.H_dominates_image β) (by rw [module_action_span_invariance.module_map_invariance]; exact hβ) ?_
    rwa [S.involution_is_identity, ← inv_div]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
