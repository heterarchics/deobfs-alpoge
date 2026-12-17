import Proofs.nilpotent_exponential_map

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular

theorem member_implies_condition {D : data_bundle_almost_complex_lattice_automorphic} {r M : ℕ} {τ : sq_matrix D.n ℚ} (h : τ ∈ submodule_extension_structure D r M) : D.matroid_isomorphism D τ := h.2.1.elim fun _ d =>
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h.1⟩
def projection_pair_data {V : Type} [AddCommGroup V] (b : V → V → V) (Z : Fin 3 → Fin 3 → V) : Prop := ∀ i j, i ≠ j →
  b (Z i j) (b (Z i j) (Z j i)) = -(Z i j + Z i j) ∧ ∀ k, k ≠ i → k ≠ j → b (Z i j) (Z j k) = Z i k ∧ b (Z i j) (Z i k) = 0 ∧ b (Z i j) (Z k j) = 0
structure irreducible_triple_structure (D : data_bundle_almost_complex_lattice_automorphic) {K : Type} [Field K] (Z : Fin 3 → Fin 3 → vec_2 D.n K) : Prop where
  rel : projection_pair_data (ad D.L K · *ᵥ ·) Z
  all : ∀ W : Submodule K (vec_2 D.n K), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L K b *ᵥ w ∈ W) → W = ⊤
theorem irreducible_triple_structure.multiplicative_map_preserves_nilpotent {D : data_bundle_almost_complex_lattice_automorphic} {K : Type} [Field K] [CharZero K] {Z : Fin 3 → Fin 3 → vec_2 D.n K} (h : irreducible_triple_structure D Z) {i j} (d : i ≠ j) :
    IsNilpotent (ad D.L K (Z i j)) := eigenvector_implies_nilpotent_ad (h := ad D.L K (Z i j) *ᵥ Z j i) two_ne_zero (mem_wt_iff_eigenvalue.2 (by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L K (Z i j) *ᵥ _ = _ from (h.rel i j d).1, neg_neg, Int.cast_ofNat, two_smul]))
theorem main_closure_approximation (tau : main_approximation_property_padic_exponential_subring_norm) (matrix_eval_at_one : density_of_submonoid_orbit) (D : data_bundle_almost_complex_lattice_automorphic) (r : ℕ) [hr : Fact r.Prime] {Z} (S : Subgroup (GL (Fin D.n) ℚ_[r])) (sp : W.irreducibility_and_nonzero D)
    (minimum_exponential_sum_implies_zero_derivative : 3 < r) (cancellation_mod_three : irreducible_triple_structure D Z) (cl : IsClosed (S : Set (GL (Fin D.n) ℚ_[r]))) (h1 : ∀ i j (d : i ≠ j) t, exp_to_GL (cancellation_mod_three.multiplicative_map_preserves_nilpotent d) t ∈ S)
    (h2 : ∀ s ∈ S, ∀ Y (n : IsNilpotent (ad D.L _ Y)), Tendsto (fun m : ℕ => s ^ m * exp_to_GL n 1 * (s ^ m)⁻¹) atTop (𝓝 1) → exp_to_GL n 1 ∈ S) :
    (∃ j, ∀ γ ∈ D.tag_of (3 * r ^ j), ∃ g ∈ S, g.1 = theta_linear_map (map_int_to_rat γ)) ∧ W.height_growth_structure D ⊆ closure (W.over_morphism_component_properties '' {α ∈ submodule_extension_structure D r 3 | ∃ g ∈ S, g.1 = theta_linear_map α}) := by
  have e2 := (cancellation_mod_three.rel 0 1 (by decide)).1
  have f2 := (cancellation_mod_three.rel 1 0 (by decide)).1
  simp only [← two_smul ℚ_[r]] at e2 f2
  have hh := (ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (Z 0 1) (Z 1 0)).symm
  rw [ad_antisymmetric_simultaneous_diagonalization_lie (Z 1 0) (Z 0 1), mulVec_neg, ← ad_antisymmetric_simultaneous_diagonalization_lie] at f2
  generalize ad D.L ℚ_[r] (Z 0 1) *ᵥ Z 1 0 = h at e2 f2 hh
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_inj] at e2
  obtain ⟨t, hA⟩ := (bch_identity_for_nilpotent_matrices ℚ_[r] D.n _ _ _ (cancellation_mod_three.multiplicative_map_preserves_nilpotent (by decide)) (cancellation_mod_three.multiplicative_map_preserves_nilpotent (by decide)) hh).2 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, e2, ad_smul_linear_bilinear_symplectic_bounds]) (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, f2, ad_negation_simultaneous_diagonalization_lie, ad_smul_linear_bilinear_symplectic_bounds])
  have cone_span_set : Z 0 1 ∈ p_adic_condition (ad D.L _ h) 2 := mem_wt_iff_eigenvalue.2 (by simpa using e2)
  have ex : ∀ u : ℚ_[r], u ≠ 0 → ∃ s ∈ S, parabolic_automorphism_structure D.L s.1 ∧ ∀ k, ∀ w ∈ p_adic_condition (ad D.L _ h) k, s.1 *ᵥ w = u ^ k • w := fun u u0 => by
    have a := h1 0 1 (by decide)
    have b := h1 1 0 (by decide)
    obtain ⟨s, s1, s2⟩ := exists_diagonalizing_element_for_lie_element t u0
    have key : ∀ g : sq_matrix D.n ℚ_[r], (∀ k, ∀ w ∈ p_adic_condition (ad D.L _ h) k, g *ᵥ w = u ^ k • w) →
        parabolic_automorphism_structure D.L g ∧ ∀ k, ∀ w ∈ p_adic_condition (ad D.L _ h) k, g *ᵥ w = u ^ k • w := fun g e =>
      ⟨(matrix_equal_on_full_eigenspace_decomposition t fun k w m => (s2 k w m).trans (e k w m).symm : s = g) ▸ s1, e⟩
    exact ⟨_, mul_mem (mul_mem (mul_mem (a u) (b (-u⁻¹))) (a u)) (mul_mem (mul_mem (a (-1)) (b 1)) (a (-1))), key _ fun k w m => by
      simpa only [Units.val_mul, exp_to_GL, root_group_element, ad_smul_linear_bilinear_symplectic_bounds, neg_one_smul, one_smul, ad_negation_simultaneous_diagonalization_lie] using hA u k w u0 (mem_wt_iff_eigenvalue.1 m)⟩
  have nat_poly_bound_growth_bound_predicates : ∀ {s : sq_matrix D.n ℚ_[r]} {u : ℚ_[r]} {w}, s *ᵥ w = u • w → ∀ i : ℕ, s ^ i *ᵥ w = u ^ i • w := fun {s u w} e i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ s, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have hN : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ p_adic_condition (ad D.L _ h) m}, IsNilpotent (ad D.L _ Y) ∧
      ∀ c : ℚ_[r], root_group_element D (c • Y) ∈ S.toSubmonoid.map (Units.coeHom _) := fun Y ⟨m, m0, w⟩ => ⟨eigenvector_implies_nilpotent_ad m0 w, fun c => by
    have n := scalar_nilpotent_ad (eigenvector_implies_nilpotent_ad m0 w) c
    obtain ⟨s, s0, s1, s2⟩ := ex (r ^ m) (zpow_ne_zero _ p_adic_prime_nonzero)
    refine ⟨exp_to_GL n 1, h2 s s0 _ n ((exp_to_GL_continuous n).2 ▸ (((exp_to_GL_continuous n).1.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ((r : ℚ_[r]) ^ m) ^ m) (by
        rw [← _root_.zpow_mul, norm_zpow]; exact zpow_lt_one₀ height_zero_real height_one_real (mul_self_pos.2 m0)))).congr fun i =>
          eq_mul_inv_of_mul_eq (Units.ext (aeval_intertwining ?_ (scalar_nilpotent_ad n 1) (scalar_nilpotent_ad n _)).symm)), congrArg (root_group_element D) (one_smul _ _)⟩
    rw [one_smul, ← nat_poly_bound_growth_bound_predicates (s2 m _ (Submodule.smul_mem _ c w)), Units.val_pow_eq_pow_val]
    exact is_eigenvector_pow s1 i _⟩
  obtain ⟨ε, e0, witt_congruence_pair_4⟩ := cocycle_ray_open D r _ _ hN (irreducible_submodule_trivial t cone_span_set cancellation_mod_three.all)
  have fiber_norm_scaling : ∀ g, Lie.is_good_transform D.L g → approx_pair_polynomial_approximation_bounds_2 ε g 1 → ∃ u ∈ S, u.1 = g := fun g component_x d => ⟨component_x.1.unit, cl.closure_subset
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (witt_congruence_pair_4 g component_x d)), rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ γ ∈ D.tag_of (3 * r ^ j), ∃ g ∈ S, g.1 = theta_linear_map (map_int_to_rat γ) := (reversed_projection (l := r) 1 e0).exists.imp fun j d γ m => by
    obtain ⟨b, c⟩ := ((field_property_instance D _).1 γ).1 m
    rw [show theta_linear_map (map_int_to_rat γ) = gl_int_to_matrix_R ℚ_[r] γ from mod_three_cancellation_stabilizer.int_matrix_map_naturality γ]
    refine fiber_norm_scaling _ ⟨IsUnit.of_mul_eq_one _ (gl_int_to_matrix_R_inv γ).1, ad_int_equivariance b⟩ fun p q => lt_of_le_of_lt ?_ d
    obtain ⟨k, e⟩ := c p q
    rw [show (gl_int_to_matrix_R ℚ_[r] γ - 1) p q = (r : ℚ_[r]) ^ j * (3 * k : ℤ) from
      (congrFun₂ ((map_sub (Int.castRingHom ℚ_[r]).mapMatrix γ.1 1).trans (by rw [map_one]; rfl)) p q).symm.trans
        ((congrArg Int.cast e).trans (by push_cast; ring)), norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (Padic.norm_int_le_one _) (by positivity)
  refine ⟨⟨j, hj⟩, ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := ex r p_adic_prime_nonzero
  obtain ⟨a, c1, abs_le_one_cases⟩ := at_4 (K := ℚ_[r]) D.mem h
  obtain ⟨τ, h_tau_in_insert, i, v, v', i0, fx, volume_bound_measure, h_triangular_matrix, dvd_map, valuation_subring_approximation_truncation, e1, cm⟩ := tau D r 3 s.1 a three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 minimum_exponential_sum_implies_zero_derivative.ne)
    ⟨s.isUnit, s1⟩ c1 (fun b m => ⟨(abs_le_one_cases b m).1.elim fun k e => by simpa using s2 0 b (kernel_chain_stabilizes_at_zero t k e), (abs_le_one_cases b m).2⟩) _ (lt_min e0 one_pos)
  obtain ⟨v, mv, rfl⟩ := fiber_norm_scaling v volume_bound_measure fun p q => (dvd_map p q).trans_le (min_le_left _ _)
  obtain ⟨-, -, approx_norm, -⟩ := unit_near_one_has_bounded_inverse ((matrix_norm_lt_iff_entries_lt one_pos).2 fun p q => (valuation_subring_approximation_truncation p q).trans_le (min_le_right _ _))
  obtain ⟨v', h_exists_32, rfl⟩ := fiber_norm_scaling v' h_triangular_matrix fun p q => (valuation_subring_approximation_truncation p q).trans_le (min_le_left _ _)
  replace e1 : (v * (s ^ i * v') * v⁻¹).1 = theta_linear_map τ := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, e1, mul_assoc]; rfl
  refine (matrix_eval_at_one D (3 * r ^ j) τ sp (mul_pos three_pos (pow_pos hr.1.pos j)) (member_implies_condition h_tau_in_insert) fx fun fin => ?_).trans
    (closure_mono (Set.image_mono fun α m => ?_))
  · obtain ⟨N, triangular_action_conditions, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have : (v * (s ^ i * v') * v⁻¹) ^ N = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, e1]
      exact (map_pow (Rat.castHom ℚ_[r]).mapMatrix τ N).symm.trans (by rw [e, map_one]; rfl))
    have c : Commute (s ^ i) v' := Commute.pow_left (Units.ext cm) i
    rw [conj_pow, conj_eq_one_iff, c.eq, c.symm.mul_pow, ← pow_mul] at this
    have k : v'.1 ^ N * s.1 ^ (i * N) = 1 := congrArg Units.val this
    have z : ‖(of fun p _ => Z 0 1 p : sq_matrix D.n ℚ_[r])‖ ≤ ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ * ‖(of fun p _ => Z 0 1 p : sq_matrix D.n ℚ_[r])‖ := by
      rw [← norm_smul, ← show s.1 ^ (i * N) * of (fun p _ => Z 0 1 p) = ((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N) • of fun p _ => Z 0 1 p from
        Matrix.ext fun p _ => congrFun (nat_poly_bound_growth_bound_predicates (s2 2 _ cone_span_set) (i * N)) p]
      refine (congrArg norm (by rw [← mul_assoc, k, one_mul])).trans_le (coordinate_cell (g := v'.1 ^ N) ?_ _)
      exact (norm_pow_le' _ triangular_action_conditions).trans (pow_le_one₀ (norm_nonneg _) approx_norm)
    have l1 : ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ < 1 := by
      rw [norm_pow, norm_zpow]; exact pow_lt_one₀ (by positivity) (zpow_lt_one₀ height_zero_real height_one_real two_pos) (mul_pos i0 triangular_action_conditions).ne'
    have z0 : (of fun p _ => Z 0 1 p : sq_matrix D.n ℚ_[r]) = 0 := norm_le_zero_iff.1 (by_contra fun n => by nlinarith)
    have := cancellation_mod_three.all ⊥ (_root_.funext fun p => congrFun₂ z0 p p) fun b w m => by rw [show w = 0 from m, mulVec_zero]; rfl
    exact sp.1 (_root_.funext fun p => absurd (congrFun (this.ge (x := 1) trivial) p) one_ne_zero)
  obtain ⟨⟨β, b, e⟩, g, c, d⟩ := (Submonoid.closure_le (S := (pair_well_formed r D 3 ⊓ S.toSubmonoid.map (Units.coeHom _)).comap (le_pow_base_bound ℚ_[r]))).2 (by
    rintro _ (rfl | ⟨γ, g, rfl⟩)
    · exact ⟨⟨_, h_tau_in_insert, rfl⟩, _, S.mul_mem (S.mul_mem mv (S.mul_mem (S.pow_mem s0 i) h_exists_32)) (S.inv_mem mv), e1⟩
    · exact ⟨⟨_, integral_matrix_maps_to_congruence_group hr.1.pos (set_antitone_in_M (dvd_mul_right 3 _) g), rfl⟩, hj γ g⟩) m
  exact ⟨Matrix.map_injective (Rat.cast_injective (α := ℚ_[r])) e ▸ b, g, c, d⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
