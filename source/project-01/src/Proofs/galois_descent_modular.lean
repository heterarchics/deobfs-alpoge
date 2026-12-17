import Proofs.scale_bounded_quadratic_form
import Proofs.quotient_divisibility

namespace matrix_quadratic_forms_2.height_approximation_main.period_domain_height_bound

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec shimura_data_matrix_quadratic_forms

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem scalar_multiple_preserves_modular {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (pair_of_rational_vectors (Fin g))} {q : ℕ}
    {F : V (Fin g) → ℂ} (h : is_periodic_function_matrix_quadratic_forms Ω Λ q F) (c : ℂ) : is_periodic_function_matrix_quadratic_forms Ω Λ q (c • F) :=
  ⟨h.1.smul c, fun l hl => funext fun x => by
    have := congrFun (h.2 l hl) x
    simp only [sqrt_eight_lambda_eta, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [mul_left_comm, this]⟩

theorem galois_descent_modular (red : abelian_main_congruence_statement) {X : shimura_data_matrix_quadratic_forms g k Γ} {N : ℕ} (N₀ : N ≠ 0)
    (four : 4 ∣ N) (form : ∀ b, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (N ^ 2) (cone_eval_at_scaled_point N X.Ω b)) {p : ℕ}
    [Fact p.Prime] (p₂ : p ≠ 2) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {σ : Γ} {γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hσ : ∀ z, σ.1 (e z) = e (γ z)) (hγ : p_adic_power_condition ι 1 γ) {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hy : residue_pair_def e y (evaluate_quadratic_form 8 X.Ω)) (tag_of : uniform_p_adic_norm_on_family ι y) (lift_preserves : X.good_matrix_predicate σ (cone_eval_at_scaled_point N X.Ω)) :
    X.action_trivial_mod_p σ p := by
  obtain ⟨c, hc⟩ := four
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => N₀ (by rw [hc, h, mul_zero])
  have h4 : c * 4 = N := by rw [hc, mul_comm]
  obtain ⟨d, -, hd⟩ := lift_preserves
  intro n P hn hP
  refine endomorphism_fixed_point_matrix_quadratic_forms (fun m m₀ P => quotient_divisibility _ m₀ P) (X.action σ) Fact.out (l := k * c)
    (mul_ne_zero X.ne_zero c₀.ne') (fun m Q hm hQ => ?_) n P hn hP
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective Q
  have m₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have ht : m • t ∈ X.lattice := (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hQ)
  obtain ⟨t', mv⟩ := X.exists_equiv_data σ (n := 2 * m) (by positivity) t
  have act : X.action σ (t : pair_of_rational_vectors (Fin g) ⧸ X.lattice) = t' := by
    have h₁ := row_op_closed_property.val_aeval_dvd (by positivity) (one_dvd _) mv
    rwa [row_op_closed_property, Nat.cast_one, inv_one, one_smul, one_smul] at h₁
  have ht' : m • t' ∈ X.lattice := mv.approx_scalar_transfer (by positivity) ht
  have val (b) : σ.1 (cone_eval_at_scaled_point N X.Ω b (replace_form t)) = d * cone_eval_at_scaled_point N X.Ω b (replace_form t') := by
    simpa using equivariance_from_automorphic (scalar_multiple_preserves_modular (form b) d) (hd b) m₀ ht mv
  have rel : σ.1 ∘ (cone_eval_at_scaled_point 4 X.Ω · (replace_form (c • t))) = d • (cone_eval_at_scaled_point 4 X.Ω · (replace_form (c • t'))) := by
    funext b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, eval_smul_nat, scale_quadratic_form_evaluation_identity c₀ h4]
    exact val _
  have mem : c • t - c • t' ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := red g p X.Ω e ι y σ.1 γ (c • t) (c • t') m d X.symm_implies p₂ hy tag_of
    hσ hγ hm (by rw [← smul_sub, smul_comm, smul_sub m t t']; exact nsmul_mem (X.le (sub_mem ht ht')) c) rel
  have z := (QuotientAddGroup.eq_zero_iff _).2 (X.exponent _ mem)
  rw [act, ← neg_eq_zero, ← z]
  simp only [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, mul_smul, neg_sub]

end matrix_quadratic_forms_2.height_approximation_main.period_domain_height_bound
