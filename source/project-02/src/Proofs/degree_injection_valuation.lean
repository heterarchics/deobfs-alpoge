import Proofs.nonarch_valuation_approx
import Proofs.span_image_valuation_chain
import Proofs.witt_vector_span_map
import Proofs.valuation_span_transfer
import Proofs.valuation_cross_product
import Proofs.valuation_conjugation_fixed_field

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

open extended_scheme_cofinal_bounds.local_ideal_axiom target_witness_existence

theorem scaled_single_vector_in_module {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} {b : Valuation Ω ℝ≥0}
    {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {P : Finset S.dependent_pair_type} {ω : Ω} {io : S.dependent_pair_type → Fin ρ} {la : Fin ρ → Ω}
    (h : scale_constraints b M P ω io la) {V : ValuationSubring F} (hV : adjoin_simple_condition b V) (a : F) (j : Fin ρ) :
    a • up F (Pi.single j (1 : Ω)) ∈ span_scaled_image V a (submodule_of_sub F la) := by
  have h0 : la j ≠ 0 := fun e => by simpa [e] using h.size j
  have := valuation_ring_smul_mem (hV (la j)⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (h.size j)))
    (smul_mem_scaled_span (V := V) a (show _ ∈ submodule_of_sub F la from ⟨j, rfl⟩))
  rwa [smul_comm, ← cone_type.up_commutes_with_smul, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ h0] at this

theorem main_degree_injection_decomposition_result : degree_injection_with_separation_implies_decomposition := by
  intro o hS hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G k ω la τ hF hG hR hl
  obtain ⟨d₀, hd⟩ := o.valuation_frame_bundle_2 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  obtain ⟨⟨J, left_kernel_of_one_minus_eps⟩, hs⟩ := hS L Ω F t hB hg E.X b S M hP.model P hP G k hR
  choose s hs using hs
  obtain ⟨Γ, hΓ⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  set B : Finset (multiplicative_submultiplicative F ρ) := Finset.image₂ (· • ·) J (Finset.univ.image fun j => up F (Pi.single j (la j))) with h_l1_norm_height
  have u0 := fun β => mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (separates_points_by_algebra_maps.nonzero_valuation_approximation_existence (P := P) hP.model.pre β))
  have hB' : ∀ β V, solution_point_data M P β V → energy_vector B V = span_scaled_image V (G β * par_or_unit M P β ^ k β) (submodule_of_sub F la) := fun β V hV => by
    rw [energy_vector, h_l1_norm_height, Finset.coe_image₂, span_image2_eq_smul (u0 β) (left_kernel_of_one_minus_eps β V hV), Finset.coe_image, Finset.coe_univ, Set.image_univ, submodule_of_sub]
  have etale_lifting : ∀ g ∈ B, g.2 = 0 := fun g hg => by
    simp only [h_l1_norm_height, Finset.mem_image₂, Finset.mem_image] at hg
    obtain ⟨_, -, _, ⟨j, -, rfl⟩, rfl⟩ := hg
    simp [up]
  have gi : ∀ T : Finset (multiplicative_submultiplicative F ρ), g_image_finset (T.image fun g => (encode_node g 0 0 0 : ExtData Ω F ρ)) = T := fun T => by
    rw [g_image_finset, Finset.image_image]
    exact Finset.image_id
  set d := (d₀.image fun i => encode_node 0 i.s (la * i.e) i.φ) ∪ (Γ ∪ B).image fun g => (encode_node g 0 0 0 : ExtData Ω F ρ) with iterated_deriv_eq
  have g1 : Γ ∪ B ⊆ g_image_finset d := (gi _).ge.trans (Finset.image_subset_image Finset.subset_union_right)
  have g2 : ∀ g ∈ g_image_finset d, g = 0 ∨ g ∈ Γ ∨ g ∈ B := fun g hg => by
    simp only [g_image_finset, iterated_deriv_eq, Finset.mem_image, Finset.mem_union] at hg
    obtain ⟨_, ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩, rfl⟩ := hg
    exacts [.inl rfl, .inr hg]
  have perm_cond_apply : ∀ β ∈ P, up F (prime_subgroup P io la β) ∈ submodule_of_sub F la := fun β h => ⟨io β, by simp [prime_subgroup, h]⟩
  have proj_omega_action : ∀ β, prime_subgroup P io la (S.H_dominates_image β) = prime_subgroup P io la β := fun β => by simp only [prime_subgroup, conj_membership_equiv, hA.H_dominates_image]
  refine ⟨d, ((P.image fun β => s β • up F (prime_subgroup P io la β)) ∪ B).image fun g => encode_node g 0 0 0, ⟨fun i hi => ?_, ?_⟩,
    ⟨d₀, hd, fun V => ?_, fun i hi => ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), rfl⟩⟩,
    fun β V hV => ?_, fun β V hV g hg => ?_, fun β V hV => ?_, fun β V hV => ?_⟩
  · simp only [iterated_deriv_eq, Finset.mem_image, Finset.mem_union] at hi
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := hi <;> rfl
  · have e : (la * ·) '' (e_image_finset d₀ : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j)) := by
      rw [hd.analytic_factorization_through_s.2, Set.image_insert_eq, mul_zero, ← Set.range_comp]
      congr 2
      ext j i
      by_cases h : i = j <;> simp [h]
    rw [e_image_finset, iterated_deriv_eq, Finset.image_union, Finset.coe_union, Set.union_eq_self_of_subset_right, ← e]
    · simp [e_image_finset, Set.image_image, encode_node]
    · have h0 : (0 : Fin ρ → Ω) ∈ (la * ·) '' (e_image_finset d₀ : Set (Fin ρ → Ω)) := e ▸ Set.mem_insert _ _
      simp only [Finset.coe_image, Set.image_image, encode_node, e_image_finset] at h0 ⊢
      rintro _ ⟨_, -, rfl⟩
      exact h0
  · simp only [value_group_s, iterated_deriv_eq, Finset.sup_union, Finset.sup_image]
    exact sup_eq_left.2 (by simp [encode_node])
  · rw [← (hΓ β V hV).1, show sign_of_bool d V = (g_image_finset d).sup fun g => V.valuation g.2 by rw [g_image_finset, Finset.sup_image]; rfl]
    refine le_antisymm (Finset.sup_le fun g hg => ?_) (Finset.sup_mono (Finset.subset_union_left.trans g1))
    obtain rfl | h | h := g2 g hg
    · simp
    · exact Finset.le_sup (f := fun g : multiplicative_submultiplicative F ρ => V.valuation g.2) h
    · simp [etale_lifting g h]
  · obtain rfl | h | h := g2 g hg
    · simp
    · refine scaled_span_le_of_membership ?_ ((hΓ β V hV).2 g h)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact smul_mem_scaled_span _ (Set.mem_insert _ _)
      · exact scaled_span_monotone_set (Set.subset_insert _ _) (scaled_single_vector_in_module hl
          (fun _ ha => hV.1 _ (M.alg_map_mem_valuation_ideal o.k.def_X hP.model.tocompatible_valuation_axioms β ha)) _ j)
    · rw [etale_lifting g h, zero_smul, sub_zero]
      exact scaled_span_monotone_set (Set.subset_insert _ _) ((hB' β V hV).le (Submodule.subset_span h))
  · rw [← hB' β V hV, gi]
    exact le_inf (Submodule.span_mono (Finset.subset_union_right.trans g1))
      (Submodule.span_mono Finset.subset_union_right)
  · have e : ∀ β₀ ∈ P, s β₀ • up F (prime_subgroup P io la β₀) - (if β = β₀ ∨ S.H_dominates_image β = β₀ then G β₀ else 0) •
        up F (prime_subgroup P io la β₀) ∈ span_scaled_image V (G β * par_or_unit M P β ^ k β) (submodule_of_sub F la) := fun β₀ h =>
      sub_smul (s β₀) _ (up F (prime_subgroup P io la β₀)) ▸ scaled_span_contains_rescaled (u0 β) (hs β₀ β V hV) (perm_cond_apply β₀ h)
    rw [gi, energy_vector, Finset.coe_union, Submodule.span_union, show Submodule.span V (B : Set (multiplicative_submultiplicative F ρ)) = _ from
      hB' β V hV]
    refine le_antisymm (sup_le (Submodule.span_le.2 fun g hg => ?_) le_sup_right) (sup_le (scaled_span_le_of_membership ?_) le_sup_right)
    · obtain ⟨β₀, h, rfl⟩ := Finset.mem_image.1 hg
      refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left ?_)).1 (Submodule.mem_sup_right (e β₀ h))
      split_ifs with h'
      · rcases h' with rfl | rfl
        · exact smul_mem_scaled_span _ rfl
        · exact scaled_span_contains_rescaled (hR.1.ne β) (hV.1 _ (hR.1.H_dominates_image β)) (by rw [proj_omega_action]; rfl)
      · simp
    · rintro _ rfl
      have m : ∀ β₀ ∈ P, β = β₀ ∨ S.H_dominates_image β = β₀ → G β₀ • up F (prime_subgroup P io la β₀) ∈ Submodule.span V
          ↑(P.image fun β => s β • up F (prime_subgroup P io la β)) ⊔ span_scaled_image V (G β * par_or_unit M P β ^ k β) (submodule_of_sub F la) := fun β₀ h h' => by
        have := e β₀ h
        rw [if_pos h'] at this
        exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Submodule.subset_span
          (Finset.mem_image_of_mem _ h)))).1 (Submodule.mem_sup_right this)
      by_cases h : β ∈ P
      · exact m β h (.inl rfl)
      by_cases h' : S.H_dominates_image β ∈ P
      · have := hR.1.H_dominates_image (S.H_dominates_image β)
        rw [S.involution_is_identity, M.module_map_invariance] at this
        exact scaled_span_membership_integral_section_main (hR.1.ne _) (hV.1 _ this) (proj_omega_action β ▸ m _ h' (.inr rfl))
      · simp [prime_subgroup, h, h', cone_type.scale_zero_id]

theorem secondary_degree_injection_valuation_bound_result : prop_c_degree_injection_and_specialization_implies_valuation_bound := by
  intro o hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hl hd
  obtain ⟨d₀, h₀, transcendence_basis_implies_intermediate_field_generation, hφ⟩ := hd.sum_map_inl_x
  obtain ⟨l1, q_times_H1_times_exp_le_H1_pi⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d₀ hF hc h₀
  have pre := hP.model.pre
  have x0 := separates_points_by_algebra_maps.nonzero_valuation_approximation_existence (P := P) pre
  have g_at_base : ∀ β, M.gen E.X β ≠ 0 := fun β h => (o.valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB E.X b S M pre).1.1.ne β (by simp [h])
  set τ := t - algebraMap L Ω c with hτ
  have h_intro_64 : τ ≠ 0 := fun e => by
    obtain ⟨δ, h1, h2, -⟩ := hE.lift
    rw [sub_eq_zero.1 e, h2] at h1
    exact zero_ne_one h1
  have nd : ∀ β ∈ P, w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧ b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧
      b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1 := fun β h => by
    have e : M.v (S.H_dominates_image β).1 (M.par β) = b.1 (w (io β)) := by
      rw [← pre.ext (S.H_dominates_image β).1, ← hA.width β h, map_mul, M_v_par_eq_one pre, mul_one]
    have kronecker_delta_index : b.1 (w (io β)) ≠ 0 := by
      rw [← e]
      simpa [par_or_unit, h] using x0 β
    have p := (hk.pow β h).2
    refine ⟨by simpa using kronecker_delta_index, (algebraMap Ω F).injective ?_, e ▸ p, ?_, ?_⟩
    · rw [← hl.node β h, hA.width β h, map_mul, Algebra.smul_def]
    · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 kronecker_delta_index), ← e]
      exact l1 β h
    · rw [← pow_le_one_iff_of_nonneg zero_le hN.ne', p]
      exact pow_le_one₀ zero_le (pre.par β).1.2.2
  have main_auxiliary_existence_polynomial_coefficient_bounds_approxima : ∀ j, b.1 (E.κ ⬝ᵥ Pi.single j (la j) * τ) ≤ 1 := fun j => by
    rw [dotProduct_single]
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, h, rfl⟩ := h
      obtain ⟨h1, h2, -, h4, h5⟩ := nd β h
      rw [show E.κ (io β) * la (io β) * τ = τ * E.κ (io β) / w (io β) * ω by rw [← h2]; field_simp, map_mul]
      exact mul_le_one' h4 h5
    · rw [hl.one j fun β h1 h2 => h ⟨β, h1, h2⟩, mul_one, mul_comm]
      exact hc.base j
  have matrix_dim : ∀ e ∈ e_image_finset d, e ∈ bounded_degree_set b.1 d := fun e he i hi => by
    rw [hd.analytic_factorization_through_s.1 i hi, one_smul]
    exact Submodule.subset_span he
  have e1 : submodule_of_sub F la ⊆ up F '' bounded_degree_set b.1 d := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, matrix_dim _ (hd.analytic_factorization_through_s.2.ge (.inr ⟨j, rfl⟩)), rfl⟩
  refine ⟨fun V hV => ?_, c, fun v frame_derivative_formula => ?_⟩
  swap
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (hd.analytic_factorization_through_s.2.ge (Set.mem_insert _ _))
    have := frame_derivative_formula i hi
    rw [hd.analytic_factorization_through_s.1 i hi, one_smul, hd.analytic_factorization_through_s.2] at this
    clear frame_derivative_formula
    induction this using Submodule.span_induction with
    | mem e he =>
      obtain rfl | ⟨j, rfl⟩ := he
      exacts [by simp, main_auxiliary_existence_polynomial_coefficient_bounds_approxima j]
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, add_mul]; exact b.1.map_add_le hx hy
    | smul a x _ hx => rw [Subring.smul_def, dotProduct_smul, smul_eq_mul, mul_assoc, map_mul]; exact mul_le_one' a.2 hx
  obtain ⟨β, hβ⟩ : ∃ β, solution_point_data M P β V := by
    obtain ⟨β, h⟩ := o.valuation_extension_property_via_adjoin.centre L Ω F t hB E.X b S M pre V hV
    rcases V.mem_or_inv_mem (par_or_unit M P (S.H_dominates_image β) / par_or_unit M P β) with h' | h'
    · exact ⟨β, h, h'⟩
    · exact ⟨S.H_dominates_image β, by rwa [M.module_map_invariance], by rwa [S.involution_is_identity, ← inv_div]⟩
  have sl : log_derivative_set E d₀ ⊆ log_derivative_set E d := fun _ ⟨i, hi, e⟩ => (hφ i hi).elim fun j h => ⟨j, h.1, by rw [h.2, e]⟩
  have xV := conjugation_fixed_field_valuation.valuation_membership_preserved hP hβ.1 β (.inl rfl)
  have lie_subalgebra_from_embedding : ∀ (a a' : F) e, a' ≠ 0 → a * algebraMap Ω F (E.κ ⬝ᵥ e * τ) / a' ∈ V →
      a • linear_map_from_kappa E.κ (up F e) ∈ span_scaled_image V a' (log_derivative_set E d) := fun a a' e h0 h => by
    convert scaled_span_contains_rescaled h0 h (sl (q_times_H1_times_exp_le_H1_pi β V hβ.1).1) using 1
    rw [← map_smul, linear_map_from_kappa_apply, witt_vector_valuation_span.dot_product_up_map]
    simp [mul_assoc, h_intro_64]
  obtain ⟨z, m, derivation_pair_in_closure, m1, total_scale, power_p_minus_one_in_closure, double_poly_map⟩ : ∃ z m : F, z ^ N * (par_or_unit M P β ^ k β) ^ 2 ∈ V ∧ m ^ N / par_or_unit M P β ^ k β ∈ V ∧
      (par_or_unit M P β ^ 2)⁻¹ • up F (prime_subgroup P io (1 : Fin ρ → Ω) β) = z • up F (prime_subgroup P io la β) ∧
      z * algebraMap Ω F (E.κ ⬝ᵥ prime_subgroup P io la β * τ) ∈ V ∧ valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (up F (prime_subgroup P io la β)) ∈ span_scaled_image V m (log_derivative_set E d) := by
    by_cases h : β ∈ P ∨ S.H_dominates_image β ∈ P
    swap
    · exact ⟨0, 0, by simp [hN.ne'], by simp [hN.ne'], by simp [prime_subgroup, h, cone_type.scale_zero_id], by simp,
        by simp [prime_subgroup, h, cone_type.scale_zero_id, ← linear_map_from_kappa_apply]⟩
    obtain ⟨⟨h1, h2, h3, h4, -⟩, reduction_coordinate_height_dichotomy, h7⟩ : (w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧
        b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧ b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1) ∧ ω ≠ 0 ∧
        algebraMap Ω F (w (io β)) = par_or_unit M P β * par_or_unit M P (S.H_dominates_image β) := by
      simp only [par_or_unit, conj_membership_equiv, h, if_true]
      rcases h with h | h
      · exact ⟨nd β h, (hk.pow β h).1, (hA.width β h).symm⟩
      · exact ⟨by simpa [hA.H_dominates_image, hk.H_dominates_image] using nd _ h, (hk.pow _ h).1,
          by simpa [hA.H_dominates_image, S.involution_is_identity, mul_comm] using (hA.width _ h).symm⟩
    have u1 := hV (ω ^ N / w (io β) ^ k β) (by simp [h3, h1])
    have primrec_snd_unpair := hV (w (io β) ^ k β / ω ^ N) (by simp [h3, h1])
    have witt_vector_generator_root_height_bounds_3_2 := hV _ h4
    have a0 : algebraMap Ω F (la (io β)) ≠ 0 := by simpa using left_ne_zero_of_mul (h2 ▸ reduction_coordinate_height_dichotomy)
    have := x0 β
    have := x0 (S.H_dominates_image β)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hk.one β).2
    simp only [← h2, map_div₀, map_pow, map_mul, h7] at u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
    refine ⟨(par_or_unit M P β ^ 2 * algebraMap Ω F (la (io β)))⁻¹, algebraMap Ω F ω, ?_, ?_, ?_, ?_, ?_⟩
    · convert mul_mem primrec_snd_unpair (pow_mem hβ.2 e) using 1
      simp only [inv_pow, mul_pow, div_pow]
      field_simp
      ring
    · convert mul_mem u1 (pow_mem (conjugation_fixed_field_valuation.valuation_membership_preserved hP hβ.1 _ (.inr rfl)) (k β)) using 1
      simp only [← h2, map_mul, h7, mul_pow]
      field_simp
    · ext j
      · by_cases h' : j = io β <;> simp [up, prime_subgroup, h, h']
        field_simp
      · simp [up]
    · convert mul_mem witt_vector_generator_root_height_bounds_3_2 hβ.2 using 1
      simp only [prime_subgroup, h, if_true, dotProduct_single, map_mul]
      field_simp
    · rw [← one_smul F (valuation_subring_ring_hom_quadratic_adjoin_valuation _ _)]
      refine lie_subalgebra_from_embedding 1 _ _ (by simpa using reduction_coordinate_height_dichotomy) ?_
      convert witt_vector_generator_root_height_bounds_3_2 using 1
      simp only [prime_subgroup, h, if_true, dotProduct_single, map_mul, ← h2, h7]
      field_simp
  have u0 := mul_ne_zero (hG.eval_term.ne β) (pow_ne_zero (k β) (x0 β))
  have perm_cond_apply : prime_subgroup P io la β ∈ e_image_finset d := hd.analytic_factorization_through_s.2.ge <| by
    unfold prime_subgroup
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  refine ⟨G β, par_or_unit M P β ^ k β, z, m, prime_subgroup P io la β, (lam β, 1), hG.eval_term.ne β, pow_ne_zero _ (x0 β),
    by rw [transcendence_basis_implies_intermediate_field_generation, h₀.size β V hβ.1], ?_, matrix_dim _ perm_cond_apply, ⟨1, _, perm_cond_apply, (one_smul _ _).symm⟩, pow_mem xV _, derivation_pair_in_closure, m1, rfl,
    fun g hg => scaled_span_monotone_set (Set.insert_subset_insert e1) (total_scale ▸ hd.sec β V hβ g hg), fun g hg => ?_, double_poly_map,
    fun v frame_derivative_formula => ((hd.sub β V hβ).le.trans (sup_le le_sup_left ((scaled_span_monotone_set e1).trans le_sup_right)))
      (Submodule.subset_span frame_derivative_formula),
    Submodule.mem_sup_left ((hd.sub β V hβ).ge (Submodule.mem_sup_left (smul_mem_scaled_span _ rfl)))⟩
  · rw [hd.top β V hβ, level_weight, ← o.scalar_compat L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1, mul_comm (G β), map_div₀]
    have : V.valuation (M.gen E.X β) ≠ 0 := by simpa using g_at_base β
    field_simp
  · rw [← sub_add_cancel g (g.2 • (lam β, 1)), ← linear_map_from_kappa_apply, map_add, map_smul]
    refine add_mem (linear_map_smul_span_membership _ ?_ (total_scale ▸ hd.sec β V hβ g hg))
      (smul_weighted_span_membership _ (fun s hs => scaled_span_contains_rescaled u0 ?_ (sl hs)) (q_times_H1_times_exp_le_H1_pi β V hβ.1).2)
    · rintro _ (rfl | ⟨j, rfl⟩)
      · rw [map_smul, smul_smul]
        exact lie_subalgebra_from_embedding _ _ _ u0 (by rwa [mul_assoc, mul_div_cancel_left₀ _ u0])
      · exact lie_subalgebra_from_embedding _ _ _ u0 (by rw [mul_div_cancel_left₀ _ u0]; exact hV _ (main_auxiliary_existence_polynomial_coefficient_bounds_approxima j))
    · obtain ⟨i, hi, rfl⟩ := subadditive_monotone_function_weight_system_pairing_2.mem_set_iff_exists_finset hg
      rw [← div_div_eq_mul_div, ← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (div_ne_zero u0 (g_at_base β)), ← hd.top β V hβ]
      exact Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.g.2) hi

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
