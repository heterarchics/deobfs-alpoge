import Proofs.lattice_cover_lifting
import Proofs.modular_form_existence

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

open NumberField factorial_growth_bounds_and_computability

theorem binomial_coefficient_product {β S : ℕ → ℕ} (s : ∀ n, modular_form_existence_property (β n) n (S n)) :
    existence_with_height_bound_matrix_quadratic_forms β (fun n => (aux_func_bS_composition (β n) (S n)).factorial) fun n k =>
      tower_height_expression (β n) n (S n) k := by
  intro K _ n A k R ζ hn hd abbrev_polynomial_in_X ⟨d₂, good⟩ k₀ dvd root
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) abbrev_polynomial_in_X
  have : NeZero (scaled_tower_exponent_bound (topological_krull_dim A) k) :=
    ⟨by unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms; positivity⟩
  obtain ⟨e, he⟩ := primitive_root_2M2_characterization.1 root
  obtain ⟨F⟩ := ((main_conjecture_statement_matrix_quadratic_forms_7 K).2 A e).1
  obtain ⟨χ, hχ⟩ := (main_conjecture_statement_matrix_quadratic_forms_7 K).1
  obtain ⟨_, hE, inv⟩ := (s n).l_function_interpolation_from_existence K A e _ F d₁ d₂ hK good χ hχ
  obtain ⟨Y, cover⟩ := F.surjective_onto_interval hχ hE (Nat.factorial_ne_zero _) inv
  beta_reduce at dvd ⊢
  generalize (aux_func_bS_composition (β n) (S n)).factorial = q at *
  obtain ⟨j, hj⟩ : q ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : abelian_data (topological_krull_dim A) k (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)))
    (fixing_subgroup_galois_scheme_definitions (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := (s n).period_relation_from_existence (bound_b_k (β n) k) K A e _ F d₁ d₂ hK good _
    (bound_b_k (topological_krull_dim A) k) X (by unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (tower_exponent_bound_monotone_in_first_argument (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, h_dim_4, classes, table⟩ :=
    main_effective_result (X := X) main_conjecture_statement_matrix_quadratic_forms_7 abelian_variety_isomorphism_criterion
    main_equivalence_prop_holds span_membership_property_holds cover d₂ hn hK.1 ((discr_coprime_equivalence_holds K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans abbrev_polynomial_in_X))
    ⟨le_rfl, good⟩ c₀ h low rfl rfl
  simp only [tower_height_expression]
  refine ⟨m, C, valid, small, h_dim_4, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he,
    X.symmetric_implies,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, lattice_map_smul_gaussian_sum_identities, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end matrix_quadratic_forms.solution_search_encoding
