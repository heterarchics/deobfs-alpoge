import Proofs.ultrametric_norm_one_value
import Proofs.quotient_torsion_injectivity
import Proofs.lattice_torsion_decomposition

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module

noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem padic_power_coprime {L : field_structure_def} {p q : ℕ} [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {γ : stabilizer_of_intermediate_field L} (f : p_adic_power_condition ι q γ.1)
    (r : ℕ) : p_adic_power_condition ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := integral_lattice_valuation.var_selector ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := K.tau_power_compatibility hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

theorem existence_field_embedding {n : Type} [Fintype n] [DecidableEq n] {L : field_structure_def} [NumberField L] (Y : Ab L e ε n) {p : ℕ}
    [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} (t : p ≠ 2)
    (u : ∀ γ : stabilizer_of_intermediate_field L, p_adic_power_condition ι 1 γ.1 → ∀ j, phi_power_extension Y.Φ γ (2 ^ j)) : ∃ (F : Type) (_ : Field F) (E : ℚ → F)
      (θ : pair_of_rational_vectors n → F), lattice_reindexing_linear_maps.K.quadratic_fourier_condition E θ ∧ (2 : F) ≠ 0 ∧ theta_non_degenerate 2 θ ∧ ∀ (τ : stabilizer_of_intermediate_field L) q, q ≠ 0 → p_adic_power_condition ι q τ.1 →
        phi_power_extension Y.Φ τ (2 * 4 ^ 2) → ∀ a a' : pair_of_rational_vectors n, Y.Φ τ a = a' →
          ∃ c, ∀ b, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 E θ a b ^ q = c * vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 E θ a' b := by
  have h := K.period_lattice_transport Y.ex_mem_degree_sum
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := integral_lattice_valuation.var_selector ι
  obtain ⟨a₀, -, m₀, max_valuation⟩ := p_adic_norm_maximization Y.to_algebra_object Y.ex_mem_degree_sum (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d))
    ι u
  have p₀ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  obtain ⟨ϑ, hθ⟩ : ∃ ϑ : pair_of_rational_vectors n → R, ∀ a, Y.θ a = Y.θ a₀ * ϑ a := ⟨fun a => ⟨Y.θ a / Y.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div, div_le_one p₀]; exact (max_valuation a).1)⟩, fun a => (mul_div_cancel₀ _ m₀).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ → R, ∀ s, ε s = w s := ⟨fun s => ⟨ε s, (hR _).2 (K.epsilon_rational_value_norm_one h s).le⟩, fun _ => rfl⟩
  have k := K.ring_hom_preserves_structure ρ h m₀ hw hθ
  have s : theta_non_degenerate 2 fun a => ρ (ϑ a) := fun a => (max_valuation a).2.imp fun b o => ⟨o.1, fun z => by
    have := o.2
    rw [hθ (a + b), map_mul, norm_mul, mul_eq_left₀ p₀.ne'] at this
    exact ((hρ _).1 z).ne this⟩
  refine ⟨F, _, _, _, k, K.two_ne_zero_in_F_algebraic_lattice_fourier_analysis (p := p) t, s, fun τ q q₀ f fx a a' v => ?_⟩
  obtain ⟨x, v₁, v₂⟩ : ∃ x : pair_of_rational_vectors n → extended_index_type_sieve_bilinear_intersection_axioms n 4 → R,
      (∀ a b, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε Y.θ a b = Y.θ a₀ * x a b :=
    ⟨fun a b => w (cross_term_matrix (project_to_tail b) (4 • a)) * ϑ (4 • a + project_to_tail b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, hw, hθ (4 • a + project_to_tail b), mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := galois_equivariance_of_theta Y fx v
  simp only [v₁]
  refine (K.rho_power_proportionality hR hρ q₀ f (κ := y * Y.θ a₀ / τ.1 (Y.θ a₀)) (fun b => ?_)
    (by simpa only [v₁] using K.triple_absorption.nonvanishing_component_exists k s a) (by simpa only [v₁] using K.triple_absorption.nonvanishing_component_exists k s a')).imp
    fun _ => And.right
  have := hy b
  rw [v₂, v₂, map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).2 m₀), mul_comm, this, mul_assoc]

end lattice_reindexing_linear_maps.finite_cover_structure
