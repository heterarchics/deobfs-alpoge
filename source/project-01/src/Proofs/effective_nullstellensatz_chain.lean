import Proofs.effective_nullstellensatz_induction
import Proofs.linear_form_properties
set_option autoImplicit false

namespace ideal_saturation_main_theorems.F
open MvPolynomial ideal_saturation_main_theorems.F.linear_forms_and_integrality_conditions

theorem implication_chain_effective_nullstellensatz_implication_chain_2 : base_hypotheses_structure → bounded_degree_factorization_effective_nullstellensatz_implication_chain → maximal_prime_divisibility := by
  intro _ pair_to_vector_embedding N n K _ _ O π I adjugate_times_eval pi sum_is_type_fn st hom s' pr
  have pi_ne_zero_3 : π.1 ≠ 0 := fun z => pi.ne_zero (Subtype.ext z)
  obtain ⟨l, hl⟩ : ∃ l, X l ∉ saturation_2 (I.comap (map O.subtype) ⊔ Ideal.span {C π}) := not_forall.1 fun h => pr.ne_top ((Ideal.eq_top_iff_one _).2 fun l =>
    (h l l).elim fun e q => ⟨e + 1, by rwa [mul_one, pow_succ]⟩)
  obtain ⟨j₀, h⟩ := pair_to_vector_embedding N n K O π I adjugate_times_eval pi sum_is_type_fn st hom s' _ ⟨pr, fun f q m l => (q l).imp fun e p => by
      obtain ⟨j, c, a, -, b⟩ := index_var hom p (e + m)
      rw [← homogeneous_component_mul_of_homogeneous (isHomogeneous_X_pow l e), b]
      exact add_mem (Submodule.mem_sup_left a) (Submodule.mem_sup_right (Ideal.mem_span_singleton.2 ⟨c, rfl⟩)),
    fun f q l => ⟨0, by rwa [pow_zero, one_mul]⟩, ⟨l, hl⟩, 0, fun _ => 1, fun l => ⟨isHomogeneous_one _ _, by rw [pow_zero, sub_self]; exact zero_mem _,
      fun f q => by rwa [one_mul]⟩⟩ 1
  obtain ⟨P, -, p1, p2⟩ := sum_is_type_fn.integral K (RingHom.id K)
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := integrality_gluing (pow_ne_zero j₀ pi_ne_zero_3) fun a => bound (l := l) pi hom
    (fun f q => p2 f ((p1 f).2 fun l => ⟨0, by rw [pow_zero, one_mul]; exact (congrArg (· ∈ _) (map_id f)).mp (Ideal.mem_map_of_mem _ q)⟩))
    fun f e j u v => h f _ j u v fun w => hl (pr.mem_of_pow_mem e w)
  exact ⟨g, ⟨g1, g2⟩, fun a q i => ⟨⟨_, eta2_over_eta3_cubed _ (alg_indep_elim pi_ne_zero_3 hom g1 g2 q) i⟩, Subtype.ext (mul_inv_cancel_left₀ pi_ne_zero_3 _).symm⟩⟩

end ideal_saturation_main_theorems.F
