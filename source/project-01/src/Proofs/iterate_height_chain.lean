import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K shimura_data_matrix_quadratic_forms

variable {e C : ℕ → ℕ → ℕ} {d G : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem iterate_G_ge_b (j : ℕ) (x : ℕ × ℕ × ℕ) : x.2.2 ≤ ((triple_step_function e C d G)^[j] x).2.2 := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih => exact le_trans (by simp only [triple_step_function]; omega) (ih (triple_step_function e C d G x))

private theorem bounded_height_and_action_data.mono {g k} {X : shimura_data_matrix_quadratic_forms g k Γ} {D D' H H'} (h : X.bounded_height_and_action_data D H) (hD : D ≤ D') (hH : H ≤ H') :
    X.bounded_height_and_action_data D' H' := by
  obtain ⟨⟨L, _, _, i, y, a, b, c⟩, S, s, t⟩ := h
  exact ⟨⟨L, _, ‹_›, i, y, a, b.trans hD, c.trans hH⟩, S, s, t.trans hH⟩

theorem main_result_chain_2 : lattice_scaling_hermitian_bounds → log_integral_estimates → cyclic_subgroup_proportionality → basis_extension_real_linear → period_domain_height_bound → period_domain_height_bound_variant := by
  intro rules morphism_preserves_height_properties_via_composition zero restrict low e C invariant_2 G Γ X d a η i₀ hd fixed height
  have h_complexity_nn := height.1
  suffices key : ∀ j g k (Y : shimura_data_matrix_quadratic_forms g k Γ) (φ : Hom Y X) b ν B, g < j → g ≤ G → φ.isometry_reflects_lattice → 0 < ν →
      ν • a - φ.real b ∈ X.lattice_from_period_matrix_abelian_variety_classification → X.punctured_disk_root_topology a ((triple_step_function e C d G)^[j] (k, ν, B)).2.2 η from
    key _ G 1 X (.identity_is_polynomial_growth X) a 1 1 G.lt_succ_self le_rfl Hom.hom_id_property one_pos (by simp [Hom.identity_is_polynomial_growth])
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro g k Y φ b ν B hj hG hφ w_measure hb
    have up := iterate_G_ge_b (e := e) (C := C) (d := d) (G := G) j (triple_step_function e C d G (k, ν, B))
    rw [Function.iterate_succ_apply]
    change B + k + ν + ν ^ 2 * auxiliary_double_sum_bound e C d (G + k) ≤ _ at up
    obtain ⟨f₁, h₁⟩ := (rules _ _ _ X a η fixed).2 ν _ w_measure.ne' hb
    obtain ⟨p₁, p₂⟩ := morphism_preserves_height_properties_via_composition _ _ _ X _ _ Y φ b hφ
    have f₂ := p₁.1 f₁
    rcases eq_or_ne g 0 with rfl | g₀
    · exact ⟨ν, w_measure, by omega, .inl (by rwa [Subsingleton.elim b 0, map_zero, sub_zero] at hb)⟩
    by_cases test : Y.vanishing_on_multiples_implies_zero (double_sum_factorial_bound e C d (G + k)) b
    · have one : 1 ≤ ν ^ 2 := Nat.one_le_pow _ _ w_measure
      refine ⟨ν, w_measure, by omega, .inr ⟨g, hG, k, by omega, Y, φ, b, hφ, hb, bounded_height_and_action_data.mono
        (low e C invariant_2 _ _ _ Y d _ b _ g₀ (by omega) i₀ hd f₂ ((p₂ i₀ f₂ _).1 (h₁ height)) test) (by nlinarith) ?_⟩⟩
      rw [← mul_assoc, mul_comm _ (_ ^ 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_self.trans up) h_complexity_nn
    obtain ⟨p, q, hp, hq, x, hx⟩ := zero _ _ _ Y (double_sum_factorial_bound e C d (G + k)) (G + k + double_sum_factorial_bound e C d (G + k)) b (by omega)
      (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _) f₂ test
    obtain ⟨g', hg', Y', φ', hφ', range⟩ := restrict _ _ _ Y _ p q (Nat.factorial_ne_zero _) hp hq
    obtain ⟨b', hb'⟩ := range x
    refine ih g' _ Y' (φ.comp φ') b' _ _ (by omega) (by omega) (hφ.comp hφ') (mul_pos w_measure (Nat.factorial_pos _)) ?_
    have := add_mem (nsmul_mem hb (auxiliary_nat_function_t_def (G + k + double_sum_factorial_bound e C d (G + k))).factorial) (φ.hom_preserves_voronoi hx)
    rw [map_sub, map_nsmul, ← hb', smul_sub, sub_add_sub_cancel, ← mul_smul, mul_comm] at this
    exact this

end matrix_quadratic_forms_2.height_approximation_main
