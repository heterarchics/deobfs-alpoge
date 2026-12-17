import Proofs.inductive_dimension_interpolation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem exp_add_homomorphism (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, Complex.exp_add]
theorem exp_finset_sum_to_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]
theorem ex_nat_mul_pow (n : ℕ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
theorem is_algebraic_monotone_subfield {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t := by
  obtain ⟨P, hP, e⟩ := ht
  exact ⟨P.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hP,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact e⟩
theorem element_of_subfield_is_algebraic {E : Subfield ℂ} {t : ℂ} (h : t ∈ E) : IsAlgebraic E t := isAlgebraic_algebraMap (⟨t, h⟩ : E)
theorem ratio_in_multiplicative_set {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ pair_action_identity K x :=
  (le_sup_right : _ ≤ pair_action_identity K x) (Subfield.subset_closure ⟨c₀, c, rfl⟩)
def basis_product {κ : Type} (x : κ → ℂ) (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
theorem monomial_additive_exponent {κ : Type} (x : κ → ℂ) (β γ : κ →₀ ℕ) : basis_product x (β + γ) = basis_product x β * basis_product x γ :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem monomial_sum_finsupp_to_prod {κ ι : Type} (x : κ → ℂ) (s : Finset ι) (f : ι → κ →₀ ℕ) : basis_product x (∑ i ∈ s, f i) = ∏ i ∈ s, basis_product x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [basis_product]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, monomial_additive_exponent, ih]
theorem map_castSucc {κ κ' : Type} (x : κ' → ℂ) (f : κ → κ') (β : κ →₀ ℕ) : basis_product x (β.mapDomain f) = basis_product (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem monomial_pointwise_product {κ : Type} (x t : κ → ℂ) (β : κ →₀ ℕ) : basis_product (fun k => x k * t k) β = basis_product x β * basis_product t β := by
  simp only [basis_product, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
theorem ratio_of_evaluations_in_subfield {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) (K : Subfield ℂ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    {β β' : coefficient_sum_type g r M →₀ ℕ} (h : equivalent_quadratic_forms 𝔲 β β') : basis_product (co M T) β / basis_product (co M T) β' ∈ pair_action_identity K (D.θ T) := by
  classical
  obtain ⟨γ, e, h0, hj⟩ := D.gen T hT {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, h, ⟨h.1.symm, fun S hS => (h.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨j, e1⟩ := hj β (by simp)
  obtain ⟨j', e2⟩ := hj β' (by simp)
  have n0 : basis_product (co M T) γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (h0 k hk)
  rw [← mul_div_mul_right _ _ n0, ← monomial_additive_exponent, ← monomial_additive_exponent, e1, e2, monomial_sum_finsupp_to_prod, monomial_sum_finsupp_to_prod, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => ratio_in_multiplicative_set K (D.θ T) (j' i) (j i)
theorem relation_preserved_under_map_domain {r' M : ℕ} {𝔲 : Sub r} {h_sub : Sub r'} (f : coefficient_sum_type g r M → coefficient_sum_type g r' M)
    (hf : ∀ S' ∈ h_sub, ∃ S ∈ 𝔲, ∀ k, fin_enum_to_poly_ring (f k).1 ⬝ᵥ S' *ᵥ fin_enum_to_poly_ring (f k).1 = fin_enum_to_poly_ring k.1 ⬝ᵥ S *ᵥ fin_enum_to_poly_ring k.1)
    {β β' : coefficient_sum_type g r M →₀ ℕ} (h : equivalent_quadratic_forms 𝔲 β β') : equivalent_quadratic_forms h_sub (β.mapDomain f) (β'.mapDomain f) := by
  have dg : ∀ γ : coefficient_sum_type g r M →₀ ℕ, (γ.mapDomain f).degree = γ.degree := fun γ =>
    Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by rw [dg, dg, h.1], fun S' hS' => ?_⟩
  obtain ⟨S, hS, e⟩ := hf S' hS'
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  simp only [e]; exact h.2 S hS

section
variable {n : ℕ} {R : Type} [CommRing R] {A : Matrix (Fin r) (Fin (r + n)) R}
  (hA : ∀ i j, A i j = if Fin.castAdd n i = j then 1 else 0)
include hA
theorem matrix_A_vec_mul_embedding (x : Fin (r + n) → R) : A *ᵥ x = fun i => x (Fin.castAdd n i) := by
  ext i; simp [mulVec, dotProduct, hA]
theorem quadratic_form_A_transpose_S_A (S : Matrix (Fin r) (Fin r) R) (x : Fin (r + n) → R) :
    x ⬝ᵥ (Aᵀ * S * A) *ᵥ x = (fun i => x (Fin.castAdd n i)) ⬝ᵥ S *ᵥ fun i => x (Fin.castAdd n i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_A_vec_mul_embedding hA]
theorem frobenius_subtractive (Y : Matrix (Fin (r + n)) (Fin (r + n)) R) : A * Y * Aᵀ = Y.submatrix (Fin.castAdd n) (Fin.castAdd n) := by
  ext i j; simp [mul_apply, hA]
theorem A_A_transpose_eq_one : A * Aᵀ = 1 := by
  have := frobenius_subtractive hA 1
  rwa [Matrix.mul_one, submatrix_one _ (Fin.castAdd_injective _ _)] at this
theorem A_A_transpose_S_A_A_transpose_eq_S (S : Matrix (Fin r) (Fin r) R) : A * (Aᵀ * S * A) * Aᵀ = S := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, A_A_transpose_eq_one hA, Matrix.one_mul, Matrix.mul_assoc, A_A_transpose_eq_one hA, Matrix.mul_one]
end
theorem embedding_matrix_entry (n : ℕ) (i : Fin r) (j) : zero_linear_map r n i j = if Fin.castAdd n i = j then 1 else 0 := rfl
theorem embedding_matrix_entry_alt (n : ℕ) (i : Fin r) (j) : map_to_real_x (zero_linear_map r n) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [map_to_real_x, map_apply, embedding_matrix_entry]; split_ifs <;> simp
theorem embedding_matrix_entry_transpose (n : ℕ) (i : Fin r) (j) : real_cast_bound_at_level (map_to_real_x (zero_linear_map r n)) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [real_cast_bound_at_level, map_apply, embedding_matrix_entry_alt]; split_ifs <;> simp
theorem castAdd_ne_natAdd_theta_series_lie_algebra {n : ℕ} (i : Fin r) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd r j := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem restrict_to_castAdd_range {n : ℕ} (o : optional_ordered_pair (r + n)) : ∃ o₁ : optional_ordered_pair r, ∀ i, fin_enum_to_poly_ring o (Fin.castAdd n i) = fin_enum_to_poly_ring o₁ i := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl⟩
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(a, b), h⟩, fun i => by simp [fin_enum_to_poly_ring]⟩
    | right b => exact ⟨some ⟨(a, a), le_rfl⟩, fun i => by simp [fin_enum_to_poly_ring, castAdd_ne_natAdd_theta_series_lie_algebra]⟩
  | right a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(b, b), le_rfl⟩, fun i => by simp [fin_enum_to_poly_ring, castAdd_ne_natAdd_theta_series_lie_algebra]⟩
    | right b => exact ⟨none, fun i => by simp [fin_enum_to_poly_ring, castAdd_ne_natAdd_theta_series_lie_algebra]⟩
theorem evaluation_map_disjoint_extension (n : ℕ) (o₁ : optional_ordered_pair r) : ∃ o : optional_ordered_pair (r + n), (∀ i, fin_enum_to_poly_ring o (Fin.castAdd n i) = fin_enum_to_poly_ring o₁ i) ∧
    ∀ j, fin_enum_to_poly_ring o (Fin.natAdd r j) = 0 := by
  rcases o₁ with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨some ⟨(Fin.castAdd n a, Fin.castAdd n b), h⟩, fun i => by simp [fin_enum_to_poly_ring],
      fun j => by simp [fin_enum_to_poly_ring, (castAdd_ne_natAdd_theta_series_lie_algebra _ _).symm]⟩
theorem binary_valued_entries (o : optional_ordered_pair r) (j : Fin r) : fin_enum_to_poly_ring o j = 0 ∨ fin_enum_to_poly_ring o j = 1 := by
  rcases o with _ | o
  · exact Or.inl rfl
  · simp only [fin_enum_to_poly_ring, Option.elim]; split_ifs <;> simp

theorem add_symmetric_preserves_properties (l : symplectic_orbit_axioms_bundle) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm) :
    T + corner_pair g S ∈ extended_siegel_domain g r ∧ delta_i (T + corner_pair g S) = delta_i T ∧ abs_ev (T + corner_pair g S) = abs_ev T ∧
      at_5 (T + corner_pair g S) = at_5 T + S := by
  obtain ⟨-, a, -, b⟩ := (l.orbit_decomposition_axioms_2 g r).1 T hT
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 (delta_i T) hT.2 (abs_ev T) (at_5 T + S) (a.add hS)
  rw [b]; exact ⟨c1, c2, abs_le_one_cases, main_result_step_three⟩
theorem pull_transforms_invariants (l : symplectic_orbit_axioms_bundle) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    pull D T ∈ extended_siegel_domain g r' ∧ delta_i (pull D T) = delta_i T ∧ abs_ev (pull D T) = abs_ev T * map_to_real_x D ∧
      at_5 (pull D T) = (real_cast_bound_at_level (map_to_real_x D))ᵀ * at_5 T * real_cast_bound_at_level (map_to_real_x D) := by
  have a : (at_5 T)ᵀ = at_5 T := ((l.orbit_decomposition_axioms_2 g r).1 T hT).2.1
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (l.orbit_decomposition_axioms_2 g r').2.1 (delta_i T) hT.2 (abs_ev T * map_to_real_x D) ((real_cast_bound_at_level (map_to_real_x D))ᵀ * at_5 T * real_cast_bound_at_level (map_to_real_x D))
    (by simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, a, Matrix.mul_assoc])
  exact ⟨c1, c2, abs_le_one_cases, main_result_step_three⟩
theorem co_extension_product_formula (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) {n M : ℕ} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (w : Fin n → ℂ) {o : optional_ordered_pair (r + n)}
    {o₁ : optional_ordered_pair r} (h : ∀ i, fin_enum_to_poly_ring o (Fin.castAdd n i) = fin_enum_to_poly_ring o₁ i) (c : separating_model_data g M) : co M (pair_shift T w) (o, c) = co M T (o₁, c) *
      ∏ j, ex ((fin_enum_to_poly_ring o (Fin.natAdd r j) : ℂ) * (w j * fin_enum_to_poly_ring o (Fin.natAdd r j)) / 2) := by
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := pull_transforms_invariants l (zero_linear_map r n) hT
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three⟩ := add_symmetric_preserves_properties l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) w))
  rw [pair_shift, (((bound_iterated g (r + n)).1 _ c1).2.2.2 M (o, c)).1, (((bound_iterated g r).1 _ hT).2.2.2 M (o₁, c)).1, c2, abs_le_one_cases, main_result_step_three, p2, two_pow_le_ack_three, pow_four_le_two_pow,
    ← mulVec_mulVec, matrix_A_vec_mul_embedding (embedding_matrix_entry_alt n), add_mulVec, dotProduct_add, quadratic_form_A_transpose_S_A (embedding_matrix_entry_transpose n), add_div, exp_add_homomorphism, ← exp_finset_sum_to_prod, mul_assoc]
  simp only [h]
  congr 3
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, Finset.sum_div]

theorem lie_subalgebra_in_normalizer (l : symplectic_orbit_axioms_bundle) (𝔢 : Sub r) {A : matrix_over (g + r) ℚ} (h : is_block_upper_triangular A) : A ∈ (pair_well_formed g 𝔢).normalizer := by
  obtain ⟨h1, c, hc⟩ := h
  obtain ⟨a, v, S, ha, -, rfl⟩ := ((l.seminorm_axioms_2 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => ?_
  obtain ⟨S', hS', rfl⟩ := ((l.seminorm_axioms_2 g r).2.2.1 𝔢 y).1 hy
  refine ((l.seminorm_axioms_2 g r).2.2.1 𝔢 _).2 ⟨(2 * c) • S', 𝔢.smul_mem _ hS', ?_⟩
  rw [Ring.lie_def, ((l.seminorm_axioms_2 g r).1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [anti_commutes_with_J])]
  simp [make_tuple]
theorem property_monotone_finset {𝔲 h_sub : Sub r} (h : 𝔲 ≤ h_sub) : pair_well_formed g 𝔲 ≤ pair_well_formed g h_sub :=
  LieSubalgebra.lieSpan_mono fun _ ⟨S, a, b⟩ => ⟨S, h a, b⟩
theorem project_lie_subalgebra_monotone {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {𝔩 coset_elem : Lie (g + r)} (h : 𝔩 ≤ coset_elem) : filter_add_step D 𝔩 ≤ filter_add_step D coset_elem :=
  LieSubalgebra.lieSpan_mono fun _ ⟨c, a, v, S, x, y⟩ => ⟨c, a, v, S, h x, y⟩

theorem linear_independent_from_algebraic_independent {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) {w : ℕ → Fin n → ℂ}
    (hw : ∀ k j, ex (w k j / 2) = κ j + k) : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  have key : ∀ (s : Finset (ℕ × Fin n)) (a : ℕ × Fin n → ℤ), ∑ i ∈ s, a i • w i.1 i.2 = 0 → ∀ i ∈ s, a i ≤ 0 := by
    intro s a e i hi
    by_contra hn
    have e1 : ∑ p ∈ s, ((a p).toNat : ℂ) * (w p.1 p.2 / 2) = ∑ p ∈ s, ((-a p).toNat : ℂ) * (w p.1 p.2 / 2) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← zero_div (2 : ℂ), ← e, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ((a p).toNat : ℂ) - ((-a p).toNat : ℂ) = a p := by exact_mod_cast Int.toNat_sub_toNat_neg (a p)
      rw [← sub_mul, this, zsmul_eq_mul]; ring
    have e2 := congrArg ex e1
    simp only [exp_finset_sum_to_prod, ex_nat_mul_pow, hw] at e2
    have g_inverse_lipschitz : (∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (a p).toNat : MvPolynomial (Fin n) ℚ) =
        ∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (-a p).toNat :=
      algebraicIndependent_iff_injective_aeval.1 h (by simpa using e2)
    have eventually_property_c_at_top := congrArg (eval fun j => if j = i.2 then -(i.1 : ℚ) else 1) g_inverse_lipschitz
    simp only [map_prod, map_pow, map_add, eval_X, eval_C] at eventually_property_c_at_top
    rw [Finset.prod_eq_zero hi (by simp; omega)] at eventually_property_c_at_top
    refine Finset.prod_ne_zero_iff.2 (fun p _ => ?_) eventually_property_c_at_top.symm
    by_cases hp : p = i
    · rw [hp, show (-a i).toNat = 0 by omega, pow_zero]; exact one_ne_zero
    refine pow_ne_zero _ ?_
    split_ifs with h2
    · intro h3
      have : (p.1 : ℚ) = i.1 := by linarith
      exact hp (Prod.ext (by exact_mod_cast this) h2)
    · positivity
  intro s a e i hi
  have h1 := key s a e i hi
  have h2 := key s (-a) (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, e, neg_zero]) i hi
  simp only [Pi.neg_apply] at h2
  omega

theorem normalized_transfer_map (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {n : ℕ} {X' : triplet_structure (g + r)} (hX : X' ∈ extended_siegel_domain g r) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (E : Fin n → neighborhood_structure r ℚ) {w : ℕ → Fin n → ℂ} (hw : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2)
    (hs : ∀ k, (∑ j, w k j • real_cast_bound_at_level (map_to_real_x (E j))).IsSymm) :
    ∃ k, pair_well_formed g (Submodule.span ℚ (Set.range E)) ≤ combined_lie_algebra 𝔲 (X' + corner_pair g (∑ j, w k j • real_cast_bound_at_level (map_to_real_x (E j)))) := by
  by_contra hn
  simp only [not_exists] at hn
  let U : Set ℂ := insert 1 (Set.range (fun p : Fin r × Fin r => at_5 X' p.1 p.2) ∪
    Set.range fun p : fin_g_coproduct g × Fin r => (abs_ev X' p.1 p.2 : ℂ))
  have fU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert 1
  have key : ∀ k, ∃ β : Fin n → ℚ, β ≠ 0 ∧ ∑ j, β j • w k j ∈ Submodule.span ℚ U := fun k => by
    obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three⟩ := add_symmetric_preserves_properties l hX (hs k)
    have hk := hn k
    generalize X' + corner_pair g (∑ j, w k j • real_cast_bound_at_level (map_to_real_x (E j))) = X at c1 c2 abs_le_one_cases main_result_step_three hk
    obtain ⟨v₀, s₀, hs₀, hw₀⟩ := (l.stabilizer_axioms_2 g r X c1).1
    have of_symm_c : stabilizes_low_vectors (six_zero_instance 1 v₀ s₀) := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v₀, s₀, hs₀, rfl⟩
    obtain ⟨-, t1, t2, -⟩ := l.h_symplectic_axioms g r _ of_symm_c
    have m1 := ((l.complex_conjugation_axioms_2 g r X c1).2.2.2 _ of_symm_c).1
    have A1 := (((l.orbit_stabilizer_axioms_2 g r).2.2 _ m1).2.2.2.2.2 𝔲 hu).1
    have w_of_EE_identity : central_element g r ∈ combined_lie_algebra 𝔲 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) X) := (le_sup_left : _ ≤ combined_lie_algebra 𝔲 _) hw₀
    obtain ⟨three_way_shifted_sum, le, eq, -⟩ := (l.stabilizer_axioms_2 g r _ m1).2.2.1 _ A1.2.1 (LieSubalgebra.le_normalizer _ w_of_EE_identity)
    have submatrix_2 := (((l.stabilizer_axioms_2 g r _ m1).2.1 _ _ _ three_way_shifted_sum).1.1 (eq w_of_EE_identity ▸ A1)).2.2
    obtain ⟨j₀, hj⟩ : ∃ j, E j ∉ p_ne_two_jet_integral_uniqueness (combined_lie_algebra 𝔲 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) X)) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      refine hk fun A hA => (t2 𝔲 X c1 A).2 (le ?_)
      obtain ⟨S, hS, e⟩ := ((l.seminorm_axioms_2 g r).2.2.1 _ _).1 ((t1 _ A).1 hA)
      exact LieSubalgebra.subset_lieSpan ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S,
        Submodule.span_le.2 (Set.range_subset_iff.2 hc) hS, e⟩
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hj
    let Λ : triplet_structure r →ₗ[ℂ] ℂ := ∑ a, ∑ b, (f (single a b 1) : ℂ) • Matrix.entryLinearMap ℂ ℂ a b
    have param_shift : ∀ Y, Λ Y = ∑ a, ∑ b, f (single a b 1) • Y a b := fun Y => by
      simp [Λ, LinearMap.sum_apply, Rat.smul_def]
    have h_lambda_eq_f : ∀ S : neighborhood_structure r ℚ, Λ (S.map (Rat.cast : ℚ → ℂ)) = f S := fun S => by
      conv_rhs => rw [matrix_eq_sum_single S]
      simp only [param_shift, map_sum, map_apply, Rat.smul_def]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show single a b (S a b) = S a b • single a b (1 : ℚ) by simp, map_smul, smul_eq_mul]; push_cast; ring
    have integrality_conditions_main : ∀ S : neighborhood_structure r ℚ, real_cast_bound_at_level (map_to_real_x S) = S.map (Rat.cast : ℚ → ℂ) := fun S => by ext; simp [real_cast_bound_at_level, map_to_real_x]
    have z : Λ (at_5 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) X)) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_ submatrix_2
      rintro _ ⟨S, hS, rfl⟩
      have : f S = 0 := f2 hS
      simp [h_lambda_eq_f, this]
    obtain ⟨x1, c0_prime_bound, -⟩ := (l.orbit_decomposition_axioms_2 g r).1 X c1
    have n0_times_c0_cubed_bound := ((l.orbit_decomposition_axioms_2 g r).2.1 (delta_i X) c1.2 (abs_ev X) (at_5 X) c0_prime_bound).2.2.2.2 1 (one_mem _) v₀ s₀ hs₀
    have nz_witness : toR (1 : matrix_over g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
    rw [x1, ((G.f.gram_det_bounds g).2.2.1 _).1, nz_witness, Matrix.one_mul] at n0_times_c0_cubed_bound
    have witt_trunc_lift : (real_cast_bound_at_level (map_to_real_x s₀ + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x v₀) (abs_ev X))).IsSymm :=
      ((hs₀.map _).add ((((l.seminorm_axioms_2 g r).1 ℝ 0 0 0 0 0 (map_to_real_x v₀) (abs_ev X) 0 0).2.2.2.1).smul _)).map _
    rw [n0_times_c0_cubed_bound, ((l.orbit_decomposition_axioms_2 g r).2.1 (delta_i X) c1.2 _ _ (c0_prime_bound.add witt_trunc_lift)).2.2.2.1, main_result_step_three, abs_le_one_cases, map_add, map_add, map_sum] at z
    refine ⟨fun j => f (E j), fun h => f1 (congrFun h j₀), ?_⟩
    have e : ∑ j, f (E j) • w k j = -(Λ (at_5 X') + Λ (real_cast_bound_at_level (map_to_real_x s₀ + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x v₀) (abs_ev X')))) := by
      simp only [map_smul, integrality_conditions_main, h_lambda_eq_f, smul_eq_mul] at z
      simp only [Rat.smul_def, mul_comm _ (w k _)]
      linear_combination z
    have boolean_component_weight : ∀ (q : ℚ) i b, ((q : ℂ) * (abs_ev X' i b : ℂ)) ∈ Submodule.span ℚ U := fun q i b => by
      rw [← Rat.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨(i, b), rfl⟩)))
    have left_kernel_of_one_minus_eps : J (Fin g) ℝ = map_to_real_x (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [map_to_real_x, J, one_apply, apply_ite]
    rw [e, param_shift, param_shift]
    refine neg_mem (add_mem (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (Or.inl ⟨(a, b), rfl⟩)))) (sum_mem fun a _ => sum_mem fun b _ =>
        Submodule.smul_mem _ _ ?_))
    have e2 : real_cast_bound_at_level (map_to_real_x s₀ + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x v₀) (abs_ev X')) a b = s₀ a b • (1 : ℂ) +
        (∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ j b : ℚ) : ℂ) * (abs_ev X' i a : ℂ) -
          ∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ i a : ℚ) : ℂ) * (abs_ev X' j b : ℂ)) := by
      simp only [real_cast_bound_at_level, make_tuple, left_kernel_of_one_minus_eps, map_to_real_x, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply,
        transpose_apply, smul_eq_mul, Rat.smul_def, Finset.sum_mul, mul_sub, Finset.mul_sum]
      push_cast
      congr 2
      · ring
      all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => boolean_component_weight _ _ _) (sum_mem fun _ _ => sum_mem fun _ _ => boolean_component_weight _ _ _))
  choose β bound_iterated k_leq_R_bound using key
  have li : LinearIndependent ℚ fun k => ∑ j, β k j • w k j := by
    rw [linearIndependent_iff'] at hw ⊢
    intro s a e k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (bound_iterated k)
    have := hw (s ×ˢ Finset.univ) (fun p => a p.1 * β p.1 p.2) (by
      rw [Finset.sum_product, ← e]
      simp only [Finset.smul_sum, mul_smul]) (k, j) (by simp [hk])
    exact (mul_eq_zero.1 this).resolve_right hj
  have := fU.to_subtype
  have := LinearIndependent.finite_of_le_span_finite _ li U (Set.range_subset_iff.2 k_leq_R_bound)
  exact not_finite ℕ
end theta_series_lie_algebra
