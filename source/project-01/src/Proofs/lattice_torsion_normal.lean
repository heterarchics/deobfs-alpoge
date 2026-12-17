import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.theta_series_modular_space
import Proofs.galois_degree_bounds

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Module shimura_data_matrix_quadratic_forms

namespace lattice_torsion_normal_core

variable {g k N : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ}

theorem omega_lattice_compatibility (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : cone_eval_at_scaled_point N X.Ω b = embed_option_sigma X.Ω N (project_to_tail b) := by
  funext a
  have e : replace_form (project_to_tail b) = scaled_y0 b := by ext <;> simp [replace_form, project_to_tail, scaled_y0]
  rw [cone_eval_at_scaled_point, theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies, embed_option_sigma, e]

theorem lattice_membership_lattice_torsion_normal_core (N₀ : N ≠ 0) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : lattice_rationality_condition X.lattice N (project_to_tail b) := fun l hl => by
  obtain ⟨z, hz⟩ := integer_valued_sequences.bilinear_form_integer_valued (integer_valued_sequences.smul_representative_mem N₀ b) (X.le hl)
  exact ⟨z, by
    rw [← hz, cross_term_matrix, cross_term_matrix, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩

theorem lattice_index_bound (N₀ : N ≠ 0) (hN : Even N) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) :
    is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (N ^ 2) (cone_eval_at_scaled_point N X.Ω b) :=
  omega_lattice_compatibility b ▸ lattice_function_congruence_even hN (lattice_membership_lattice_torsion_normal_core N₀ b)

theorem torsion_fixed_subgroup (X : shimura_data_matrix_quadratic_forms g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action σ y = y := by
  let T := {y : pair_of_rational_vectors (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.torsion_bound_abelian_variety n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.torsion_bound_abelian_variety n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction Γ T :=
    { smul σ y := ⟨X.action σ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action σ τ) y.1) }
  refine ⟨(MulAction.toPermHom Γ T).ker, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

theorem normal_core_index_divides_factorial {G : Type*} [Group G] (H : Subgroup G) (h : H.index ≠ 0) :
    H.normalCore.index ∣ H.index.factorial := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

end lattice_torsion_normal_core

open lattice_torsion_normal_core in
theorem adjoined_subfield : lattice_torsion_normal_core := by
  unfold lattice_torsion_normal_core forall_object_satisfies
  intro g k Γ X N N₀ hN
  have k₀ := X.ne_zero
  obtain ⟨H, H₀, H₁, fix⟩ := torsion_fixed_subgroup X (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by positivity)
  have lift_preserves : ∀ σ ∈ H, ∃ c : ℂ, c ≠ 0 ∧
      ∀ b, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (cone_eval_at_scaled_point N X.Ω b) (c • cone_eval_at_scaled_point N X.Ω b) := fun σ hσ => by
    obtain ⟨c, c₀, hc⟩ := theta_series_eigenvalue_existence (σ := σ) N₀ hN (fix σ hσ)
    exact ⟨c, c₀, fun b => by rw [omega_lattice_compatibility]; exact hc _ (lattice_membership_lattice_torsion_normal_core N₀ b)⟩
  have ne : ∀ a, ∃ b, cone_eval_at_scaled_point N X.Ω b a ≠ 0 := fun a => by
    by_contra! h
    exact nonvanishing_of_nonzero_coefficients X.symm_implies hN N₀ ((N : ℝ) • a) (funext h)
  refine ⟨⟨N₀, hN, lattice_index_bound N₀ hN, H, H₀, lift_preserves⟩, ne, fun d Γ₀ hd => ?_⟩
  have i₀ : (H.map Γ.subtype).index ≠ 0 := by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero H₀ Γ₀
  have dvd := normal_core_index_divides_factorial _ i₀
  have c₀ : (H.map Γ.subtype).normalCore.index ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) dvd
  have c₁ : (H.map Γ.subtype).normalCore.index ≤ (d * factorial_bound_gkn g k N).factorial := by
    refine (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le ?_)
    rw [Subgroup.index_map_subtype, mul_comm]
    exact Nat.mul_le_mul hd H₁
  obtain ⟨L, _, _, -, i, lie_algebra_map_abbrev, mem, -⟩ := normal_subgroup_galois_extension _ c₀
  refine ⟨L, _, ‹_›, i, lie_algebra_map_abbrev.trans c₁, fun a ha => ?_⟩
  obtain ⟨b₀, h₀⟩ := ne a
  have fixed (b) : ∀ τ ∈ (H.map Γ.subtype).normalCore,
      τ (cone_eval_at_scaled_point N X.Ω b a / cone_eval_at_scaled_point N X.Ω b₀ a) = cone_eval_at_scaled_point N X.Ω b a / cone_eval_at_scaled_point N X.Ω b₀ a := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hτ)
    obtain ⟨c, c₀, hc⟩ := lift_preserves σ hσ
    obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := ha σ N N₀ hN
    have e (b') : σ.1 (cone_eval_at_scaled_point N X.Ω b' a) = κ * (c • cone_eval_at_scaled_point N X.Ω b') a :=
      hκ _ _ (lattice_index_bound N₀ hN b')
        ((eigenvalue_eigenspace_submodule X.Ω X.lattice (N ^ 2)).smul_mem c (lattice_index_bound N₀ hN b')) (hc b')
    rw [Subgroup.coe_subtype, map_div₀, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ infinite_place_coefficient_data, mul_div_mul_left _ _ c₀]
  choose y hy using fun b => mem _ (fixed b)
  refine ⟨y, cone_eval_at_scaled_point N X.Ω b₀ a, h₀, funext fun b => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

end matrix_quadratic_forms_2.height_approximation_main
