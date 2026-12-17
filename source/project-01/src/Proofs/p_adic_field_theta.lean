import Proofs.padic_coprime_embedding
import Proofs.theta_quadratic_scaling

namespace matrix_quadratic_forms_2

open Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic vanishing_ideal_cone_geometry.antisymmetric_bilinear_lattice Polynomial lattice_reindexing_linear_maps lattice_reindexing_linear_maps.K lattice_reindexing_linear_maps.K.triple_absorption

theorem p_adic_field_existence {L : field_structure_def} [NumberField L] {e E g} (X : Ab L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (h_eight_divides_r : 8 ∣ r) (u : full_data_transcendence_bounded_freeness ε fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => X.θ (project_to_tail b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : pair_of_rational_vectors (Fin g) → F), quadratic_fourier_condition E' θ' ∧
      theta_non_degenerate 2 θ' ∧ condition_P E' ∧ ∀ τ q, q ≠ 0 → p_adic_power_condition ε q τ.1 → phi_power_extension X.Φ τ 32 → ∀ a a' : pair_of_rational_vectors (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, theta_term_vanishing_ideal_cone_geometry 4 E' θ' a b ^ q = c * theta_term_vanishing_ideal_cone_geometry 4 E' θ' a' b := by
  have h := period_lattice_transport X.ex_mem_degree_sum
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := integral_lattice_valuation.var_selector ε
  obtain ⟨m, ϑ, m0, hθ, conditional_select⟩ := existence_of_lattice_factorization hR hρ t h h_eight_divides_r r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (epsilon_rational_value_norm_one h s).le⟩
  have k := ring_hom_preserves_structure ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := two_ne_zero_in_F_algebraic_lattice_fourier_analysis (F := F) t
  have s := k.card_product_bound_T t' h_eight_divides_r r₀ conditional_select
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : quadratic_fourier_condition (fun s => ε (E s)) fun a => ε (ϑ a) := ring_hom_preserves_structure (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4, ε (ϑ (a + project_to_tail b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (X.ex_mem_degree_sum.sg.vector_x_one_ne_zero (m := 4) (by decide) four_ne_zero (replace_form ((4 : ℚ)⁻¹ • a)))
    rw [torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation X.ex_mem_degree_sum, theta_term_vanishing_ideal_cone_geometry, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := nonvanishing_shift_implies_property k t' s fun a => by
    obtain ⟨b, o⟩ := norm_one_value_existence k' two (epsilon_rational_value_norm_one h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.ex_mem_degree_sum.ex, ring_automorphism_lifting.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : pair_of_rational_vectors (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 → R,
      (∀ a b, theta_term_vanishing_ideal_cone_geometry 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, theta_term_vanishing_ideal_cone_geometry 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (cross_term_matrix (project_to_tail b) (4 • a)) * ϑ (4 • a + project_to_tail b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [theta_term_vanishing_ideal_cone_geometry, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := finite_cover_structure.galois_equivariance_of_theta X fx u
  simp only [v]
  refine (rho_power_proportionality hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by simpa only [v] using nonvanishing_component_exists k s' a)
    (by simpa only [v] using nonvanishing_component_exists k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : field_structure_def} [NumberField L] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g p : ℕ} (X : Ab L e E (Fin g)) [Fact p.Prime]
  {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_eight_divides_r : 8 ∣ r)
include t r₀ h_eight_divides_r

theorem phi_extension_to_coprime (u : full_data_transcendence_bounded_freeness ε fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => X.θ (project_to_tail b)) {τ} (f : p_adic_power_condition ε 1 τ.1)
    (fx : phi_power_extension X.Φ τ 32) {N} (n : ¬ p ∣ N) : phi_power_extension X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := p_adic_field_existence X t r₀ h_eight_divides_r u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (triple_absorption.inj h (two_ne_zero_in_F_algebraic_lattice_fourier_analysis t) s prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b => (pow_one _).symm.trans (w b))).symm

theorem theta_function_existence_from_powers (u : ∀ τ : stabilizer_of_intermediate_field L, p_adic_power_condition ε 1 τ.1 → ∀ j, phi_power_extension X.Φ τ (2 ^ j)) :
    full_data_transcendence_bounded_freeness ε fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => X.θ (project_to_tail b) := fun c => by
  obtain ⟨a, -, z, m⟩ := p_adic_norm_maximization X.to_algebra_object X.ex_mem_degree_sum (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (project_to_tail c)).2
  obtain ⟨d, hd⟩ := integer_valued_sequences.exists_representative_decomposition r₀ (c := project_to_tail c + b) (by
    rw [smul_add]
    exact add_mem (integer_valued_sequences.smul_representative_mem r₀ c) (divisor_preserves_torsion_sigma_decomposition_and_lattice (.trans (by decide) h_eight_divides_r) hb))
  have := (period_lattice_transport X.ex_mem_degree_sum).left_mult_conjugation.affine_transform (project_to_tail d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul, epsilon_rational_value_norm_one (period_lattice_transport X.ex_mem_degree_sum), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (divisor_preserves_torsion_sigma_decomposition_and_lattice (by decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end matrix_quadratic_forms_2
