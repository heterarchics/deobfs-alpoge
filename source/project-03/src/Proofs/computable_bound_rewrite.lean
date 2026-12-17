import Proofs.empty_module_31
import Proofs.witt_vector_computability
import Proofs.theta_series_quadratic_forms_5
import Proofs.uniform_height_bound_5

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix bounded_height_framework.gaussian_theta_transformations

theorem computable_bound_rewrite :
    uniform_height_bound_gte2 (fun g n => 4 * complexity_bound_b g (n + 1)) fun g n M d => iterated_bound_composition g M (n + 1) * d := by
  refine fun g _ n => ⟨by unfold complexity_bound_b complexity_bound_a def_factorial_power_bound; positivity, fun M hM hd => ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_succ] using height_inequality_witt_vector_bound n.succ_ne_zero
    (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)) ((dvd_mul_right _ _).trans hd)

private theorem computable_arithmetic_combination_matrix_quadratic_forms_2 {α : Type} [Primcodable α] {B : ℕ → ℕ → ℕ → ℕ} {g n M d : α → ℕ}
    (h : Computable fun x : ℕ × ℕ × ℕ => B x.1 x.2.1 x.2.2) (hg : Computable g) (hn : Computable n) (hM : Computable M)
    (hd : Computable d) : Computable fun x => B (g x) (M x) (n x + 1) * d x :=
  number_field_discriminant_height_bounds.computable_function_closure_3.mul (h.comp (hg.pair (hM.pair (Computable.succ.comp hn))) :) hd

theorem computable_four_times_shifted : Computable₂ fun g n => 4 * complexity_bound_b g (n + 1) := by
  have h := is_computable_matrix_quadratic_forms_2
  generalize complexity_bound_b = A at h
  exact number_field_discriminant_height_bounds.computable_function_closure_3.mul (.const 4) (h.comp .fst (Computable.succ.comp .snd))

theorem computable_quadruple_product :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => iterated_bound_composition x.1 x.2.2.1 (x.2.1 + 1) * x.2.2.2 := by
  have h := is_computable_matrix_quadratic_forms_3
  generalize iterated_bound_composition = B at h
  have a := (@Computable.snd ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _)
  have k := computable_arithmetic_combination_matrix_quadratic_forms_2 h (@Computable.fst ℕ (ℕ × ℕ × ℕ) _ _)
    ((@Computable.fst ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _))
    ((@Computable.fst ℕ ℕ _ _).comp a) ((@Computable.snd ℕ ℕ _ _).comp a)
  exact k.of_eq fun _ => rfl

theorem constant_four_computable : simplified_cone_property fun _ => 4 := by
  refine fun g hg => ⟨four_pos, fun M hM h₄ Ω h L _ _ i y hy => ?_⟩
  obtain ⟨k, hk, alg⟩ := of_gaussian_theta_transformations_4 g hg
  obtain ⟨K, _, _, _, z, rfl, rfl, -⟩ := field_extension_degree_bound_matrix_quadratic_forms hM.ne' h₄ hk.ne' Ω h L i y hy
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  have N₀ : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_pos hM hk).ne'
  obtain ⟨F, _, _, _, j, w, e, c, hc⟩ := alg (M * k) (mul_pos hM hk) (dvd_mul_left _ _) z.Ω h K z.i
    (fun b => ζ ^ (∑ l, (b.1 l : ℕ) * (b.2 l : ℕ)) * z.y b) ⟨κ, funext fun b => by
      have e : gaussian_lattice_product z.Ω (scaled_base_point b) = κ * z.i (z.y b) := congrFun hκ b
      rw [twisted_eval_symmetric_case h.1, e, Pi.smul_apply, Function.comp, map_mul, map_pow, hζ, smul_eq_mul,
        mul_left_comm, ← zpow_natCast, ← ex_mul_pow, bilinear_form_evaluation_matrix_quadratic_forms]
      refine congrArg (fun t => κ * (ex t * z.i (z.y b))) ?_
      rw [Int.cast_natCast]
      simp only [dotProduct, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      clear e
      generalize M * k = N at b N₀
      push_cast
      field_simp⟩
  let u (a : Fin M) : Fin (M * k) := ⟨a * k, Nat.mul_lt_mul_of_pos_right a.2 hk⟩
  have hu (b : connected_decomposition_group_action (Fin g) M) : scaled_base_point ((u ∘ b.1, u ∘ b.2) : connected_decomposition_group_action (Fin g) (M * k)) = scaled_base_point b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    ext l <;> simp [scaled_base_point, u, mul_div_mul_right _ _ this]
  refine ⟨F, inferInstance, inferInstance, ((algebraMap K F).comp (algebraMap L K)).toAlgebra, j,
    fun f => w fun o => (u ∘ (f o).1, u ∘ (f o).2), by rw [← e]; rfl, c, funext fun f => Eq.trans ?_ (congrFun hc _)⟩
  simp only [frame_measure_product_factorization h, bilinear_form_evaluation_matrix_quadratic_forms, hu]

end matrix_quadratic_forms
