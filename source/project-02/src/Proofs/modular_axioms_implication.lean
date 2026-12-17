import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry Module Height derivation_interpolation_data

theorem trivial_proposition_instance_modular_axioms_implications : prop_implication_h_modular_axioms_implications := by
  intro Γ local_deriv_bound Φ n N f teichmuller_rep_eval
  obtain ⟨ν, P, cover⟩ := Γ.extended_poly_valuation_cond Φ.togeometric_setup_field_extension_valuation
  choose c hc using fun j l => local_deriv_bound Φ (P j).toreduction_problem_data ((P j).u l) n N f teichmuller_rep_eval
  refine ⟨∑ j, ∑ l, c j l, fun E L _ _ _ _ q W p z G a α idempotent_extension_to_smaller_motive_main pl _ val => ?_⟩
  obtain ⟨j, m⟩ := TopologicalSpace.Opens.mem_iSup.1 (cover.ge (Set.mem_univ (derivative_region q)))
  have e : Φ.π (derivative_region q) = derivative_region (p 0 ≫ Φ.π) :=
    (congrArg derivative_region idempotent_extension_to_smaller_motive_main.lifted_polynomial.1).trans (congrArg (p 0 ≫ Φ.π) (Subsingleton.elim (α := Spec (.of E)) _ _))
  obtain ⟨g, entropy_bound_m, b⟩ := ((P j).smooth _ ((P j).le m)).1 (e.symm ▸ idempotent_extension_to_smaller_motive_main.lifted_polynomial.2.2.2)
  obtain ⟨φ, hφ⟩ := ((Γ.quasi_theta_properties_2 _ (P j).U L).1 q).1 m
  let ψ : (P j).B →+* L := φ
  have k : ψ (algebraMap (P j).A (P j).B g) ≠ 0 :=
    (hφ _).2.2 ((Scheme.basicOpen_appLE Φ.π _ _ (P j).le g).ge ⟨m, b⟩)
  rw [(P j).eq' g entropy_bound_m, map_sum] at k
  obtain ⟨l, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  rw [map_mul] at k
  exact (hc j l E L q W p z G a α idempotent_extension_to_smaller_motive_main pl ((hφ _).2.1 (right_ne_zero_of_mul k)) val).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Finset.single_le_sum
      (f := fun j => ∑ l, c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) (add_nonneg (add_nonneg (Finset.sum_nonneg
        fun _ _ => zero_le_logHeight₁ _) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)) (Nat.cast_nonneg _)))

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
