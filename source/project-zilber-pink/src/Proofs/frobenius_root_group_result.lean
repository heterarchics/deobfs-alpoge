import Proofs.graded_algebra_submonoids
import Proofs.transfer_structure_congruence
import Proofs.rational_span_characterization
import Proofs.adjoint_trace_form
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
theorem sup_top_implies_existence (base : divisibility_base_property) (alg : master_axioms) (partial_sum_mul_element : bounded_lattice_approximation) (lv : F.theta_abelian_variety_heights) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (field_descent_valuation_3 : F.field_descent_valuation) (M_of : transfer_structure_congruence.step_2_commutator_property) : weight_module_invariance := by
  intro D M K _ _ M0 implies_E W hW b a ha
  have two_pow_le_ack_three : 0 < 3 * M := by omega
  have dvd_map := dvd_mul_right 3 M
  obtain ⟨r, θ, 𝒯, hb⟩ := base D (3 * M) two_pow_le_ack_three dvd_map
  obtain ⟨⟨U₀, c1, c2, abs_le_one_cases⟩, -⟩ := M_of D
  obtain rfl : U₀ = ⊤ := by
    rw [show D.exists_commute U₀ = ⊥ from (Submodule.eq_bot_iff _).2 fun a h => implies_E a ((c2 a).1 h)] at c1
    exact eq_top_of_isCompl_bot c1
  have t0 := (abs_le_one_cases _ (mem_connectedComponentIn D.mem)).1
  have A := fun U y h => (alg D _ _ θ 𝒯 two_pow_le_ack_three dvd_map hb U y h).1
  have X := A ⊤ _ t0.1
  obtain ⟨B, h, U, -, k_leq_R_bound, ⟨y, one_le_y_x, y2⟩, block_matrix_assembly, -, poly_struct_invariance, p_adic_quotient_comp⟩ := partial_sum_mul_element D _ _ θ 𝒯 two_pow_le_ack_three dvd_map hb _ X
  obtain ⟨_, -, z, integer_matrix_one, -⟩ := block_matrix_assembly y one_le_y_x y2
  obtain ⟨t1, t2⟩ := poly_struct_invariance z integer_matrix_one
  have sub := (X.2.2 _ _ ⟨{h}, Set.singleton_subset_iff.2 k_leq_R_bound, rfl⟩ (A U z t1.1).1 fun x hx => by
    by_cases e : h x = 0
    · obtain ⟨T, -, f⟩ := X.1
      exact Or.inl ⟨(f.le hx).1, by rintro _ rfl; exact e⟩
    · obtain ⟨γ, g, x', p, q⟩ := block_matrix_assembly x hx e
      exact Or.inr ⟨γ, g, x', t2 p, q⟩).resolve_left fun s => y2 ((s one_le_y_x).2 h rfl)
  obtain ⟨γ, g1, g2⟩ := (derive_transcendence_axioms_from_chain D U z t1.1).2 (3 * M) ⊤ _ t0.1 fun x hx => sub ⟨1, one_mem _, x, hx, by
    rw [show multiplicative_action_instance 1 x = gl_int_to_matrix_R ℝ 1 *ᵥ x from rfl, gl_int_to_matrix_R_one, one_mulVec]⟩
  have top := ((field_descent_valuation_3 D ⊤ _).2 t0).2.2 U z t1.1 fun x hx => by
    obtain ⟨x', p, q⟩ := g2 (show multiplicative_action_instance γ x ∈ D.shifted_set ⊤ D.y₀ from ⟨(((lv D _).1 γ).1 g1).1.2.le ⟨x, hx.1, rfl⟩, mem_real_span_top⟩)
    have q : gl_int_to_matrix_R ℝ γ⁻¹ *ᵥ gl_int_to_matrix_R ℝ γ *ᵥ x' = gl_int_to_matrix_R ℝ γ⁻¹ *ᵥ gl_int_to_matrix_R ℝ γ *ᵥ x := congrArg (gl_int_to_matrix_R ℝ γ⁻¹ *ᵥ ·) q
    rw [mulVec_mulVec, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).2, one_mulVec, one_mulVec] at q
    rwa [← q]
  rw [ad, sum_mulVec]
  refine sum_mem fun i _ => ?_
  obtain ⟨m, c, β, p, e⟩ := p_adic_quotient_comp (Pi.single i 1) (top trivial)
  have : (D.L.c i).map (Int.cast : ℤ → K) = ∑ j, (c j : K) • ((β j).1.map (Int.cast : ℤ → K) - 1) := by
    ext s t
    rw [show ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) by simp [ad, Pi.single_apply]] at e
    have := congrArg (fun A : sq_matrix D.n ℚ => (A s t : K)) e
    by_cases f : s = t <;> simpa [Matrix.sum_apply, f] using this
  rw [smul_mulVec, this, sum_mulVec]
  refine W.smul_mem _ (sum_mem fun j _ => ?_)
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨q_bracket_bound, pm_identity⟩ := ((lv D _).1 _).1 (p j).1
  exact W.smul_mem _ (sub_mem (hW _ (((lv D M).1 _).2 ⟨q_bracket_bound, fun s t => (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)).trans (pm_identity s t)⟩) a ha) ha)

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
