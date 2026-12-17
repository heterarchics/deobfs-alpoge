module
public import Proofs.bounded_dependence_degree
public import Proofs.polynomial_approximation_degree
public import Proofs.algebra_map_independence
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace step_unconditional_bound_b
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def iterated_power (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g

theorem iterated_growth_bound_dominates {G G' : ℕ → ℕ} (h : level_relation 1 G G') (g : ℕ) :
    (iterated_power G g + 1) ^ g ≤ G' g ∧ G (iterated_power G g) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_growth_2, h_sub_ne_zero, -⟩ := growth_hierarchy_axioms_holds G h.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : 1 ≤ G^[1] g := by have := hlt g; simp only [Function.iterate_one]; omega
  have a1 : g + 1 ≤ G^[2] g := (h_growth_2 1 g g 1 (up h0 (by omega)) h1).1
  have a2 : (g + 1) * (g + 1) ≤ G^[3] g := (h_growth_2 2 g _ _ a1 a1).2.1
  have a3 : g + (g + 1) * (g + 1) ≤ G^[4] g := (h_growth_2 3 g _ _ (up h0 (by omega)) a2).1
  have a_le_t_minus_invR_times_J_with_Q : g + (g + 1) * (g + 1) + 1 ≤ G^[5] g := (h_growth_2 4 g _ _ a3 (up h1 (by omega))).1
  have ackermann_bound_by_A : G^[20] (g + (g + 1) * (g + 1) + 1) ≤ G^[25] g := by
    calc _ ≤ G^[20] (G^[5] g) := hmono 20 20 _ _ le_rfl a_le_t_minus_invR_times_J_with_Q
      _ = G^[25] g := by rw [← Function.iterate_add_apply]
  have exponential_size_bound : g + g ≤ G^[1] g := (h_growth_2 0 g g g h0 h0).1
  have product_le_exponential : G (g + g) ≤ G^[2] g := (h_growth_2 1 g (g + g) (g + g) exponential_size_bound exponential_size_bound).2.2.2.2.2
  have c1 : iterated_power G g ≤ G^[28] g := by
    have s1 := (h_growth_2 25 g _ _ ackermann_bound_by_A (up product_le_exponential (by omega))).1
    have s2 := (h_growth_2 26 g _ _ s1 (up h0 (by omega))).1
    exact (h_growth_2 27 g _ _ s2 (up h0 (by omega))).1
  have c2 : iterated_power G g + 1 ≤ G^[29] g := (h_growth_2 28 g _ _ c1 (up h1 (by omega))).1
  have matrix_divisibility_implies_subspace_preservation : (iterated_power G g + 1) ^ g ≤ G^[30] g := (h_growth_2 29 g _ _ c2 (up h0 (by omega))).2.2.1
  have four_element_fin_vector : G (iterated_power G g) ≤ G^[29] g := (h_growth_2 28 g _ _ c1 c1).2.2.2.2.2
  have hj : G^[30] g ≤ G' g := by
    have t_pow_bound : 30 ≤ G^[99] g := le_trans (by norm_num) ((h_sub_ne_zero g).trans (hmono 3 99 g g (by norm_num) le_rfl))
    have h_j_le_span := h.2 g
    simp only [Function.iterate_one, iterated_99_composition] at h_j_le_span
    exact (hmono 30 (G^[99] g) g g t_pow_bound le_rfl).trans h_j_le_span
  exact ⟨matrix_divisibility_implies_subspace_preservation.trans hj, four_element_fin_vector.trans ((hmono 29 30 g g (by omega) le_rfl).trans hj)⟩

theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : bounded_algebraic_dependence e t) (he : e ≤ e') :
    bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hs.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

theorem exists_nonvanishing_evaluation_bounded {E T : Type} [Field E] [CharZero E] [Fintype T] {H : MvPolynomial T E} (hH : H ≠ 0)
    {D : ℕ} (hD : H.totalDegree ≤ D) : ∃ c : T → ℕ, (∀ i, c i ≤ D) ∧ eval (fun i => (c i : E)) H ≠ 0 := by
  classical
  by_contra! cubic_diophantine_bound_for_helper_fn
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hD)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have : x = fun i => (c i : E) := funext fun i => (hcx i).symm
    rw [this]
    exact cubic_diophantine_bound_for_helper_fn c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem total_degree_le_under_ring_map {R R' σ : Type} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem eval_map_commutes_with_reduction {E T : Type} [CommRing E] (c : T → ℕ) (a : MvPolynomial T ℤ) :
    eval (fun i => (c i : E)) (map (Int.castRingHom E) a) = ((eval (fun i => (c i : ℤ)) a : ℤ) : E) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem existence_of_special_valuation_extension (S : number_field_setup) {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] [Field Ω] [Algebra K₀ Ω] [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]
    {orthogonal_pair_l : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.base_point_condition orthogonal_pair_l ζ) {T : Finset (Fin (S.r + 1))}
    {c : T → ℕ} {w : Fin (S.r + 1) → S.E}
    (h : def_specialization S.E (Sum.elim (fun t : T => algebraMap K₀ Ω (ζ t)) fun l => algebraMap K₀ Ω (ζ l))
      (Sum.elim (fun i => (c i : S.E)) w)) :
    ∃ s : S.G.pointed_stalk_hom S.E, s.compatibility_condition_extension_data_boundedness w ∧ w orthogonal_pair_l = 1 ∧ ∀ t : T, w t = c t := by
  have h1 : w orthogonal_pair_l = 1 := by
    have := h (X (Sum.inr orthogonal_pair_l) - 1) (by simp [hζ.2.1])
    simpa [sub_eq_zero] using this
  have hT : ∀ t : T, w t = c t := fun t => by
    have := h (X (Sum.inr (t : Fin (S.r + 1))) - X (Sum.inl t)) (by simp)
    simpa [sub_eq_zero] using this
  have hρ : ∀ i, aeval w (S.ρ i) = 0 := fun i => by
    have := h (rename Sum.inr (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename]
      change aeval (algebraMap K₀ Ω ∘ ζ) _ = 0
      rw [aeval_algebraMap_apply, aeval_map_algebraMap, hζ.2.2 i, map_zero])
    rwa [aeval_rename, show (Sum.elim (fun i => (c i : S.E)) w ∘ Sum.inr) = w from rfl,
      aeval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hρ ⟨orthogonal_pair_l, hζ.1, by rw [h1]; exact one_ne_zero⟩
  exact ⟨s, hs, h1, hT⟩

end step_unconditional_bound_b

open step_unconditional_bound_b MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem is_derivation_height_main_3 : step_unconditional_bound_b := by
  intro G G' left_kernel_of_one_minus_eps hT all_evals_vanish S g θ hS K₀ _ _ _ _ Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points hloc q hq h_q_bound
  classical
  obtain ⟨h_valuation_bound_10, h_inj, hind, hsize⟩ := morphism_evaluation_at_points
  have hr : S.r + 1 ≤ g := by obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := hS; exact hr
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₀ Ω).injective
  obtain ⟨aeval_injective, h_forall_i_5, hsz'⟩ := algebraic_independence_preservation_bounded_dependence_auxiliary S (Ω := Ω) hind hsize
  have hT₀ : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
  obtain ⟨a, ha0, h_total_degree_le_s, h_sum_bound_13⟩ := all_evals_vanish (g + g) Ω S.E Empty T₀ (Fin (S.r + 1)) (fun i => i.elim)
    (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (fun l => algebraMap K₀ Ω (ζ l)) (by simp; omega) aeval_injective h_forall_i_5
    (fun l => eval_vanishes_monotone (hsz' l) (by omega))
  set D := iterated_power G g with hd_def
  have h_g_d_bound : g + g ≤ D := by simp only [hd_def, iterated_power]; omega
  have h_cast_nonneg_3 : G (g + g) ≤ D := by simp only [hd_def, iterated_power]; omega
  set a_E_j_commute : MvPolynomial T₀ S.E := map (Int.castRingHom S.E) a with h_root_set
  have h_nonzero_5 : a_E_j_commute ≠ 0 := by
    rw [h_root_set, Ne, ← map_zero (map (Int.castRingHom S.E) : MvPolynomial T₀ ℤ →+* _)]
    exact fun h => ha0 (map_injective _ (Int.castRingHom S.E).injective_int h)
  have h_total_degree_le : a_E_j_commute.totalDegree ≤ D := ((total_degree_le_under_ring_map _ _).trans h_total_degree_le_s).trans h_cast_nonneg_3
  have eval_commute_cast : ∀ c : T₀ → ℕ, eval (fun i => (c i : S.E)) a_E_j_commute = ((eval (fun i => (c i : ℤ)) a : ℤ) : S.E) := by
    intro c
    rw [h_root_set]
    exact eval_map_commutes_with_reduction c a
  obtain ⟨c₀, h_nonvanishing_6, hc₀⟩ := exists_nonvanishing_evaluation_bounded h_nonzero_5 h_total_degree_le
  have h_deriv_bound_6 : eval (fun i => (c₀ i : ℤ)) a ≠ 0 := fun h => hc₀ (by rw [eval_commute_cast, h, Int.cast_zero])
  let cc : (T₀ → Fin (D + 1)) → T₀ → ℕ := fun c =>
    if eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0 then fun i => c i else c₀
  have hcc : ∀ c, (∀ i, cc c i ≤ D) ∧ eval (fun i => (cc c i : ℤ)) a ≠ 0 := by
    intro c
    by_cases h : eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0
    · simp only [cc, if_pos h]; exact ⟨fun i => Nat.lt_succ_iff.1 (c i).2, h⟩
    · simp only [cc, if_neg h]; exact ⟨h_nonvanishing_6, h_deriv_bound_6⟩
  choose w h_witness_59 chosen_element using fun c => h_sum_bound_13 D (cc c) h_g_d_bound (hcc c).1 (hcc c).2
  choose s hs hw1 h_w_mem_t using fun c => existence_of_special_valuation_extension S (Ω := Ω) h_valuation_bound_10 (chosen_element c)
  let e := (Fintype.equivFin (T₀ → Fin (D + 1))).symm
  refine ⟨Fintype.card (T₀ → Fin (D + 1)), fun j => s (e j), fun j => w (e j), ?_, fun j => ⟨hs (e j), fun l =>
    eval_vanishes_monotone (empty_index_transitivity (h_witness_59 (e j) l)) (iterated_growth_bound_dominates left_kernel_of_one_minus_eps g).2⟩, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by omega) (hT₀.trans hr)).trans (iterated_growth_bound_dominates left_kernel_of_one_minus_eps g).1
  intro M _ _ _ _ X
  obtain ⟨P, hPdeg, approx_result_witness, h_cover_6⟩ := main_approximation_result_bounded_dependence_auxiliary S hS h_valuation_bound_10 h_inj hloc hq h_q_bound X
  obtain ⟨H, h_alg_indep_apply, h_property, h_fourth_component_5⟩ := nonvanishing_via_auxiliary_mv_polynomial left_kernel_of_one_minus_eps.1 hT.1 ζ T₀ (by simpa using hr) hind hsize P hPdeg approx_result_witness
  have comp_matrix_eq : (H * a_E_j_commute).totalDegree ≤ D := by
    refine (totalDegree_mul _ _).trans ?_
    have hA : a_E_j_commute.totalDegree ≤ G (g + g) := (total_degree_le_under_ring_map (Int.castRingHom S.E) a).trans h_total_degree_le_s
    have h_sigma_eval_sub : D = G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g := rfl
    omega
  obtain ⟨c, h_entropy_bound_4, hc⟩ := exists_nonvanishing_evaluation_bounded (mul_ne_zero h_alg_indep_apply h_nonzero_5) comp_matrix_eq
  rw [eval_mul] at hc
  have hca : eval (fun i => (c i : ℤ)) a ≠ 0 := fun h => (right_ne_zero_of_mul hc) (by rw [eval_commute_cast, h, Int.cast_zero])
  refine ⟨e.symm fun i => ⟨c i, Nat.lt_succ_of_le (h_entropy_bound_4 i)⟩, fun τ => ?_⟩
  simp only [Equiv.apply_symm_apply]
  set c' : T₀ → Fin (D + 1) := fun i => ⟨c i, Nat.lt_succ_of_le (h_entropy_bound_4 i)⟩ with hc'
  have h_sum_bound_15 : cc c' = c := by simp only [cc, hc']; rw [if_pos hca]
  have has_fderiv_series : (S.base_tag_true τ (s c')).compatibility_condition_extension_data_boundedness fun l => τ (w c' l) := S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) (hs c')
  have hτ1 : τ (w c' orthogonal_pair_l) = 1 := by rw [hw1, map_one]
  have homogeneous_submodule_as_span : Z.structure_equivalence_under_substitution S.E (S.base_tag_true τ (s c')) := by
    have : S.base_tag_true τ (s c') ∈ S.frobenius_twisted_vector Z := hloc ▸ Set.mem_univ _
    exact this
  have hspec : def_specialization S.E ζ fun l => τ (w c' l) := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_inj has_fderiv_series h_valuation_bound_10.2.1 hτ1).1 homogeneous_submodule_as_span
  have h_aeval_ne_zero_14 : aeval (fun t : T₀ => τ (w c' t)) H ≠ 0 := by
    have : (fun t : T₀ => τ (w c' t)) = fun i => (c i : S.E) := by
      funext t; rw [h_w_mem_t, h_sum_bound_15, map_natCast]
    rw [this]
    exact left_ne_zero_of_mul hc
  exact h_cover_6 _ _ has_fderiv_series hτ1 (h_fourth_component_5 S.E _ hspec h_aeval_ne_zero_14)

end valuation_height_bounds_4.derivation_height_main
