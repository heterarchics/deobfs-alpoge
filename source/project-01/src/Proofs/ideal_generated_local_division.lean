import Proofs.ideal_saturation_main_2

set_option autoImplicit false
noncomputable section
open MvPolynomial Topology derivation_frame_existence Filter
namespace ideal_saturation_main_theorems
namespace field_torsion_bound
variable {N c : ℕ} {J : Type} {G : J → hermitian_complex_structure N} {z : Fin N → ℂ}

theorem vanishing_lifting (h : ∀ j, eval z (G j) = 0) {f : hermitian_complex_structure N} (hf : f ∈ gen G) : eval z f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 h) hf
theorem of_target {f : hermitian_complex_structure N} (h : eval z f ≠ 0) : ∀ᶠ w in 𝓝 z, eval w f ≠ 0 := (continuous_eval f).continuousAt.eventually_ne h
theorem gen_monotone_span (ι : Fin c → J) : gen (G ∘ ι) ≤ gen G := Ideal.span_mono (Set.range_comp_subset_range ι G)

theorem map_div_2 (adjugate_times_eval : is_integral_multiple) (sum_is_type_fn : strong_effective_nullstellensatz_c c G) (hz : z ∈ span_set G) (f g : hermitian_complex_structure N) {y : (Fin N → ℂ) → ℂ} (and_of_pred : AnalyticAt ℂ y z)
    (e : ∀ᶠ w in 𝓝[span_set G] z, eval w f = eval w g * y w) : ∃ u f' : hermitian_complex_structure N, eval z u ≠ 0 ∧ u * f - f' * g ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := sum_is_type_fn ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => vanishing_lifting hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨u, f', a, b⟩ := adjugate_times_eval N c (G ∘ ι) κ z f g y (fun i => hz.2 _) n.2 and_of_pred (by
    filter_upwards [eventually_nhdsWithin_iff.1 e, of_target n.1, eventually_ne_nhds hz.1] with w a b d k
    exact a ⟨d, fun j => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (vanishing_lifting k (m j)))).resolve_left b⟩)
  exact ⟨u, f', a, gen_monotone_span ι b⟩

theorem height_one_ideal (lp : prime_ideal_existence_ideal_saturation_main_theorems) (sum_is_type_fn : strong_effective_nullstellensatz_c c G) (hz : z ∈ span_set G) :
    ∃ (P : Ideal (hermitian_complex_structure N)) (h : hermitian_complex_structure N), P.IsPrime ∧ gen G ≤ P ∧ eval z h ≠ 0 ∧ ∀ f ∈ P, h * f ∈ gen G := by
  obtain ⟨ι, κ, h, m, n⟩ := sum_is_type_fn ℂ (RingHom.id ℂ) z ⟨hz.1, fun _ => vanishing_lifting hz.2⟩
  rw [eval₂_id, map_mul, mul_ne_zero_iff] at n
  obtain ⟨P, pr, hP⟩ := lp N c ℂ (G ∘ ι) κ z (fun i => hz.2 _) n.2
  obtain ⟨S, hS⟩ : P.FG := IsNoetherian.noetherian P
  choose! t t0 ht using fun f => (hP f).1
  have s : ∀ f ∈ S, f ∈ P := fun f hf => hS ▸ Ideal.subset_span hf
  refine ⟨P, ∏ f ∈ S, t f, pr, Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (hP _).2 ⟨h, n.1, m j⟩), ?_, fun f hf => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f hf => t0 f (s f hf)
  · refine (Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft (hermitian_complex_structure N) (∏ f ∈ S, t f)) (gen G))).2 (fun g hg => ?_) (hS.ge hf)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem t hg
    show (∏ f ∈ S, t f) * g ∈ gen G
    rw [hq, mul_right_comm]
    exact Ideal.mul_mem_right _ _ (gen_monotone_span ι (ht g (s g hg)))
end field_torsion_bound
open field_torsion_bound

theorem graded_system_local_division_implication : graded_system_axioms → prime_ideal_existence_ideal_saturation_main_theorems → is_integral_multiple → prime_ideal_division_property → local_division_on_variety := by
  intro _ lp adjugate_times_eval membership_predicate_from_set_family N c k J _ G y B sum_is_type_fn ho mollified_bound x hx
  obtain ⟨P, h, pr, le, h0, hh⟩ := height_one_ideal lp sum_is_type_fn hx
  have vp : ∀ w ∈ span_set G, eval w h ≠ 0 → ∀ f ∈ P, eval w f = 0 := fun w hw n f hf =>
    (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (vanishing_lifting hw.2 (hh f hf)))).resolve_left n
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
  have sub : ∀ w, (∀ f ∈ P, eval w f = 0) → eval w (X l : hermitian_complex_structure N) ≠ 0 → w ∈ span_set G := fun w a b =>
    ⟨fun e => b (by rw [e, eval_X]; rfl), fun j => a _ (le (Ideal.subset_span ⟨j, rfl⟩))⟩
  obtain ⟨f, g, g_at_base, fg⟩ := membership_predicate_from_set_family N P (X l) y B k pr (fun m => hl ((eval_X l).symm.trans (vp x hx h0 _ m)))
    (fun w hw => (ho w (sub w hw.1 hw.2)).imp fun _ a => ⟨a.1, a.2.filter_mono (nhdsWithin_mono _ fun v ratio_le_sum_cross => sub v ratio_le_sum_cross.1 ratio_le_sum_cross.2)⟩)
    fun w a b => mollified_bound w (sub w a b)
  obtain ⟨y₀, a₀, e₀⟩ := ho x hx
  obtain ⟨u, f', u0, m⟩ := map_div_2 adjugate_times_eval sum_is_type_fn hx f g a₀ (by
    filter_upwards [e₀, mem_nhdsWithin_of_mem_nhds (of_target h0), self_mem_nhdsWithin] with w a b d
    rw [← a, fg w (vp w d b)])
  refine ⟨h * u, h * f', by rw [map_mul]; exact mul_ne_zero h0 u0, fun z hz => ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  by_cases n : eval z h = 0
  · rw [n, zero_mul, zero_mul]
  refine congrArg _ (by_contra fun ne => ?_)
  obtain ⟨y₁, a₁, e₁⟩ := ho z hz
  have bound_card_product_function_space : ContinuousAt (fun w => eval w f' - eval w u * y₁ w) z :=
    (continuous_eval f').continuousAt.sub ((continuous_eval u).continuousAt.mul a₁.continuousAt)
  obtain ⟨u', f'', h_in_span_3, m'⟩ := map_div_2 adjugate_times_eval sum_is_type_fn hz g 0 a₁ (by
    filter_upwards [e₁, mem_nhdsWithin_of_mem_nhds (of_target n), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (bound_card_product_function_space.eventually_ne (y := 0) (by rw [← e₁.self_of_nhdsWithin hz]; exact sub_ne_zero.2 ne))] with w a b d e
    have k := vanishing_lifting d.2 m
    rw [map_sub, map_mul, map_mul, fg w (vp w d b), a] at k
    rw [map_zero, zero_mul]
    exact (mul_eq_zero.1 (show eval w g * (eval w f' - eval w u * y₁ w) = 0 by linear_combination -k)).resolve_right e)
  rw [mul_zero, sub_zero] at m'
  exact h_in_span_3 (vp z hz n _ ((pr.mem_or_mem (le m')).resolve_right g_at_base))

end ideal_saturation_main_theorems
