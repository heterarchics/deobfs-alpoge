import Proofs.poly_exp_group_element
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict S : Set (Fin l → ℤ)} {g t : sq_matrix n R}

variable (H R) in
structure unit_separated_ring : Prop extends hypothesis_structure_nonzero_weights H R where
  constant_direction_field : Std H
  matrix_block_embedding : ∀ {i j m ν}, weight_pair_condition H i j m ν → IsUnit (m : R)
  sep : ∃ μ, ∀ a b, H.wt a ≠ H.wt b → IsUnit ((H.wt a ⬝ᵥ μ - H.wt b ⬝ᵥ μ : ℤ) : R)
theorem gen {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) (h : ∀ i, v i ≠ 0) : ∃ μ, ∀ i, v i ⬝ᵥ μ ≠ 0 := by
  by_contra! e
  have ev : ∀ i μ, MvPolynomial.eval μ (∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) = v i ⬝ᵥ μ := by simp [dotProduct]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext
    (p := ∏ i, ∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) (q := 0) fun μ => by
      obtain ⟨i, hi⟩ := e μ
      rw [map_prod, map_zero]; exact Finset.prod_eq_zero (Finset.mem_univ i) ((ev i μ).trans hi))
  exact h i (dotProduct_self_eq_zero.1 (by rw [← ev, hi, map_zero]))
theorem weight_pair_condition.commutator_identity_algebraic_group_decomposition (c : weight_pair_condition H i j m ν) : m = (H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i := by
  have := congrFun₂ c.commutator_x i i
  simp only [Matrix.smul_apply, diagonal_apply_eq, c.two, smul_eq_mul] at this
  omega
theorem Std.H_satisfies_conditions (σ : Std H) : ∃ c, 0 < c ∧ (∀ {i j m ν}, weight_pair_condition H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → unit_separated_ring H R := by
  obtain ⟨μ, hμ⟩ := gen (fun p : {p : Fin n × Fin n // H.wt p.1 ≠ H.wt p.2} => H.wt p.1.1 - H.wt p.1.2) fun p => sub_ne_zero.2 p.2
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : Fin n × Fin n =>
    ((H.L.c p.1 * H.L.c p.2 - H.L.c p.2 * H.L.c p.1) p.1 p.1).natAbs + (H.wt p.1 ⬝ᵥ μ - H.wt p.2 ⬝ᵥ μ).natAbs
  have h1 : ∀ {i j m ν}, weight_pair_condition H i j m ν → m.natAbs ≤ c := fun {i j _ _} d => by
    rw [d.commutator_identity_algebraic_group_decomposition]; exact le_of_add_le_left (hc (i, j))
  exact ⟨(almost_complex_lattice_automorphic.transpose_relation H.L ℤ).det.natAbs + 3 + c, by omega, fun d => (h1 d).trans le_add_self, fun c' e R _ u =>
    ⟨σ.h_mu_property (le_of_add_le_left e) u, σ, fun d => is_unit_mod_p_adic u d.ne ((h1 d).trans (le_of_add_le_right e)), μ, fun a b f =>
      is_unit_mod_p_adic u (by rw [← sub_dotProduct]; exact hμ ⟨(a, b), f⟩) ((le_of_add_le_right (hc (a, b))).trans (le_of_add_le_right e))⟩⟩
theorem unit_separated_ring.map (γ : unit_separated_ring H R) {R' : Type} [CommRing R'] (φ : R →+* R') : unit_separated_ring H R' :=
  ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, by
    rw [det_ring_hom_coe_int, ← map_intCast φ, ← det_ring_hom_coe_int]; exact γ.transpose_relation.map φ, fun i hi => by
      have := congrArg (Int.castRingHom R').mapMatrix (γ.constant_direction_field.uniform_ball i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from ad_single_basis_image i] at this
      rw [ad_single_basis_image]; exact this⟩, γ.constant_direction_field, fun d => map_intCast φ _ ▸ (γ.matrix_block_embedding d).map φ,
    γ.sep.imp fun _ h a b e => map_intCast φ _ ▸ (h a b e).map φ⟩
theorem Std.sub_module_action_property (σ : Std H) (hi : H.wt i ≠ 0) : ∃ j m ν, weight_pair_condition H i j m ν := ⟨_, σ.matrix_block_embedding hi (σ.weight_inverse_exists i).choose_spec.1⟩

theorem root_elem_in_unipotent (hi : H.wt i ≠ 0) (h : H.wt i ∈ Ψ) {a : R} (ha : a ∈ A) : x H i a ∈ U H A Ψ :=
  Submonoid.subset_closure ⟨i, hi, h, a, ha, rfl⟩
theorem unit_action_in_T (ν) {u : Rˣ} (h : u.1 ∈ A) (h' : u⁻¹.1 ∈ A) : H.nat_poly_bound_growth_bound_predicates ν u ∈ T H A := Submonoid.subset_closure ⟨ν, u, h, h', rfl⟩
theorem upper_monotone_in_level {M : Submonoid (sq_matrix n R)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, x H i a ∈ M) : U H A Ψ ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact h i a b c d)
theorem t_upper_bound {M : Submonoid (sq_matrix n R)} (h : ∀ ν (u : Rˣ), u.1 ∈ A → u⁻¹.1 ∈ A → H.nat_poly_bound_growth_bound_predicates ν u ∈ M) : T H A ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨ν, u, a, b, rfl⟩; exact h ν u a b)
theorem unipotent_weight_subset (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ ker_cod_restrict) : U H A Ψ ≤ U H A ker_cod_restrict := upper_monotone_in_level fun i a b _ c => root_elem_in_unipotent a (h i a b) c
theorem torus_in_group_G : T H A ≤ G H Λ A := le_sup_left
theorem U_le_G : U H A Λ ≤ G H Λ A := le_sup_right
theorem mem_G_of_mem_G_prime : p_adic_field_data H Λ A ν ≤ G H Λ A := (unipotent_weight_subset fun _ _ a => a.1).trans U_le_G
theorem root_elem_in_group_G (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) : x H i a ∈ G H Λ A := U_le_G (root_elem_in_unipotent hi h ha)
theorem G_monotone_in_Lambda {Λ' : lie_algebra_basis_structure l} (h : Λ ≤ Λ') : G H Λ A ≤ G H Λ' A := sup_le_sup_left (unipotent_weight_subset fun _ _ a => h a) _
theorem induction_on_G {p : sq_matrix n R → Prop} (h1 : p 1) (ht : ∀ t ∈ T H A, ∀ g ∈ G H Λ A, p g → p (t * g))
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, ∀ g ∈ G H Λ A, p g → p (x H i a * g)) (hg : g ∈ G H Λ A) : p g := by
  have e : G H Λ A = Submonoid.closure (_ ∪ _) := (Submonoid.closure_union _ _).symm
  rw [e] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left y hy g hg ih =>
    rcases hy with hy | ⟨i, a, b, c, d, rfl⟩
    exacts [ht y (Submonoid.subset_closure hy) g (e.ge hg) ih, hx i a b c d g (e.ge hg) ih]
def matrix_inverse_pair {X : Type} [Monoid X] (M : Submonoid X) : Submonoid X where
  carrier := {g | ∃ g' ∈ M, g * g' = 1 ∧ g' * g = 1}
  one_mem' := ⟨1, one_mem _, one_mul _, one_mul _⟩
  mul_mem' := fun {a b} ⟨a', a1, a2, a3⟩ ⟨b', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ⟨b' * a', mul_mem bound_iterated a1,
    by rw [mul_assoc, ← mul_assoc b, k_leq_R_bound, one_mul, a2], by rw [mul_assoc, ← mul_assoc a', a3, one_mul, card_le_two_pow_T]⟩
theorem T_has_inverses : T H A ≤ matrix_inverse_pair (T H A) := t_upper_bound fun ν u a b => ⟨_, unit_action_in_T ν (u := u⁻¹) b a, by simp [group_element_mul, one_in_span]⟩
theorem hypothesis_structure_nonzero_weights.U_has_inverses (γ : hypothesis_structure_nonzero_weights H R) : U H A Ψ ≤ matrix_inverse_pair (U H A Ψ) := upper_monotone_in_level fun i a b c d =>
  ⟨_, root_elem_in_unipotent a b (neg_mem d), by simp [γ.x_function_additive_in_second_arg a, x_at_zero_is_one]⟩
theorem hypothesis_structure_nonzero_weights.G_has_inverses (γ : hypothesis_structure_nonzero_weights H R) : G H Λ A ≤ matrix_inverse_pair (G H Λ A) :=
  sup_le (fun _ h => (T_has_inverses h).imp fun _ a => ⟨torus_in_group_G a.1, a.2⟩) fun _ h => (γ.U_has_inverses h).imp fun _ a => ⟨U_le_G a.1, a.2⟩
theorem diagonal_mem_unipotent_submonoid (h : 0 ∈ S) (d : Fin n → R) : diagonal d ∈ approx_condition_A H R S := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e])
theorem root_element_minus_one_mem_unipotent (h : H.wt i ∈ S) (h' : H.wt i + H.wt i ∈ S) (a : R) : x H i a - 1 ∈ approx_condition_A H R S := by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (ad_single_in_weight_support h)) (Submodule.smul_mem _ _
    (weight_support_mul (ad_single_in_weight_support (S := {H.wt i}) rfl) (ad_single_in_weight_support (S := {H.wt i}) rfl) (by rintro _ rfl _ rfl; exact h')))
theorem mem_unipotent_of_sub_one_mem (h0 : 0 ∈ S) (h : g - 1 ∈ approx_condition_A H R S) : g ∈ approx_condition_A H R S := sub_add_cancel g 1 ▸ add_mem h (diagonal_mem_unipotent_submonoid h0 _)
variable (H R) in
def transcendence_flatness_framework (C : AddSubmonoid (Fin l → ℤ)) : Submonoid (sq_matrix n R) where
  carrier := {g | parabolic_automorphism_structure H.L g ∧ g ∈ approx_condition_A H R C}
  one_mem' := ⟨one_in_subgroup, diagonal_mem_unipotent_submonoid (zero_mem C) _⟩
  mul_mem' := fun a b => ⟨a.1.mul b.1, weight_support_mul a.2 b.2 fun _ c _ d => add_mem c d⟩
theorem torus_le_unipotent_submonoid (C) : T H A ≤ transcendence_flatness_framework H R C := t_upper_bound fun ν u _ _ => ⟨group_element_property_algebraic_group_decomposition ν u, diagonal_mem_unipotent_submonoid (zero_mem C) _⟩
theorem hypothesis_structure_nonzero_weights.unipotent_le_weight_submonoid (γ : hypothesis_structure_nonzero_weights H R) {C : AddSubmonoid (Fin l → ℤ)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ C) : U H A Ψ ≤ transcendence_flatness_framework H R C :=
  upper_monotone_in_level fun i a b c _ => ⟨γ.x_in_root_space a c, mem_unipotent_of_sub_one_mem (zero_mem C) (root_element_minus_one_mem_unipotent (h i a b) (add_mem (h i a b) (h i a b)) c)⟩
theorem hypothesis_structure_nonzero_weights.group_G_le_weight_submonoid (γ : hypothesis_structure_nonzero_weights H R) : G H Λ A ≤ transcendence_flatness_framework H R Λ.toAddSubmonoid := sup_le (torus_le_unipotent_submonoid _) (γ.unipotent_le_weight_submonoid fun _ _ a => a)
theorem hypothesis_structure_nonzero_weights.G_is_in_domain (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ G H Λ A) : Lie.is_good_transform H.L g :=
  let ⟨g', _, a, b⟩ := γ.G_has_inverses h; ⟨⟨⟨g, g', a, b⟩, rfl⟩, (γ.group_G_le_weight_submonoid h).1⟩
theorem G_entries_in_A (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (G_map_subring_top A h2 Λ).ge h; exact (g a b).2
theorem commutation_diagonal_root_element (h : parabolic_automorphism_structure H.L g) (e : ∀ a, a ≠ j → g a i = 0) (a : R) : g * x H i a = x H j (g j i * a) * g := ad_commutation_implies_root_vector_relation (by
  rw [h, ← smul_mul_assoc, ← ad_smul_linear_bilinear_symplectic_bounds]
  congr 2
  ext b
  by_cases f : b = j <;> simp [f, e]) a
theorem torus_element_is_diagonal (h : t ∈ T H A) : ∃ d, t = diagonal d :=
  (t_upper_bound (M := MonoidHom.mrange (diagonalRingHom (Fin n) R)) (fun _ _ _ _ => ⟨_, rfl⟩) h).imp fun _ a => a.symm
theorem torus_commutation_with_root_element (h : t ∈ T H A) (i) (a : R) : t * x H i a = x H i (t i i * a) * t :=
  commutation_diagonal_root_element (torus_le_unipotent_submonoid ⊤ h).1 (fun b e => by obtain ⟨d, rfl⟩ := torus_element_is_diagonal h; exact diagonal_apply_ne _ e) a
theorem hypothesis_structure_nonzero_weights.up_positive_definite_criterion (γ : hypothesis_structure_nonzero_weights H R) : g ∈ p_adic_field_data H Λ ⊤ ν ↔ parabolic_automorphism_structure H.L g ∧ g - 1 ∈ approx_condition_A H R (tower_10_pow_100 Λ ν 0) :=
  have := γ.augmentation_equals_unipotent (S := Λ) (ν := ν) fun _ a _ b => add_mem a b
  ⟨fun h => this.ge h, fun h => this.le h⟩

theorem unit_separated_ring.special_perm_commutes_with_product (γ : unit_separated_ring H R) (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) (a b : R) :
    ∃ y ∈ U H ⊤ {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j}, x H i a * x H j b = x H j b * x H i a * y := by
  obtain ⟨ν, h1, h2⟩ := γ.constant_direction_field.unit_factor_two hi hj e
  let S : ℕ → ℕ → Set (Fin l → ℤ) := fun s t => {v | ∃ p q : ℕ, v = (p + s) • H.wt i + (q + t) • H.wt j}
  have k : ∀ s t s' t', ∀ v ∈ S s t, ∀ w ∈ S s' t', v + w ∈ S (s + s') (t + t') := by
    rintro s t s' t' _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by module⟩
  have z : ∀ s t, ∀ v ∈ S s t, v ∈ S 0 0 := by rintro s t _ ⟨p, q, rfl⟩; exact ⟨p + s, q + t, rfl⟩
  have P : ∀ a : R, x H i a - 1 ∈ approx_condition_A H R (S 1 0) := root_element_minus_one_mem_unipotent ⟨0, 0, by module⟩ ⟨1, 0, by module⟩
  have Q : ∀ a : R, x H j a - 1 ∈ approx_condition_A H R (S 0 1) := root_element_minus_one_mem_unipotent ⟨0, 0, by module⟩ ⟨0, 1, by module⟩
  have o : (0 : Fin l → ℤ) ∈ S 0 0 := ⟨0, 0, by module⟩
  have e1 : x H i (-a) * x H j (-b) * (x H j b * x H i a) = 1 := by
    rw [mul_assoc, ← mul_assoc (x H j _)]; simp [γ.x_function_additive_in_second_arg hi, γ.x_function_additive_in_second_arg hj, x_at_zero_is_one]
  refine ⟨x H i (-a) * x H j (-b) * (x H i a * x H j b), unipotent_weight_subset (fun _ _ a => a.1) ((γ.augmentation_equals_unipotent (S := S 1 1) (ν := ν)
    fun v a w b => k 1 1 0 0 v a w (z _ _ w b)).le ⟨((γ.x_in_root_space hi _).mul (γ.x_in_root_space hj _)).mul ((γ.x_in_root_space hi _).mul (γ.x_in_root_space hj _)), ?_⟩),
    by rw [← mul_assoc, mul_eq_one_comm.1 e1, one_mul]⟩
  rw [← e1, ← mul_sub, show x H i a * x H j b - x H j b * x H i a =
    (x H i a - 1) * (x H j b - 1) - (x H j b - 1) * (x H i a - 1) by noncomm_ring]
  refine weight_support_monotone (weight_support_mul (weight_support_mul (mem_unipotent_of_sub_one_mem o (weight_support_monotone (P _) (z _ _))) (mem_unipotent_of_sub_one_mem o (weight_support_monotone (Q _) (z _ _))) (k 0 0 0 0))
    (sub_mem (weight_support_mul (P a) (Q b) (k 1 0 0 1)) (weight_support_mul (Q b) (P a) (k 0 1 1 0))) (k 0 0 1 1)) fun v h => ⟨h, ?_⟩
  obtain ⟨p, q, rfl⟩ := h
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
  positivity
theorem K_equals_G_when_two_is_unit (h2 : IsUnit (2 : R)) : H.K A = G H ⊤ A := by
  rw [G, T, U, ← Submonoid.closure_union, graded_structure.K]
  refine congrArg _ (Set.ext fun g => or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨i, a, b, c, h, d, rfl⟩
    exact ⟨i, a, trivial, b, c, by rw [x, ← h2.mul_left_cancel (d.trans (Ring.mul_inverse_cancel _ h2).symm)]⟩
  · rintro ⟨i, a, -, b, c, rfl⟩
    exact ⟨i, a, b, c, _, Ring.mul_inverse_cancel _ h2, rfl⟩

theorem approximate_derivation_structure : definable_lattice_transfer := fun n l H σ => by
  obtain ⟨c, c0, c1, c2⟩ := σ.H_satisfies_conditions
  refine ⟨c, c0, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.lift_mul_invariance
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨K_equals_G_when_two_is_unit γ'.two, fun g h => ⟨γ'.G_is_in_domain h, G_entries_in_A γ.two h, (γ'.G_has_inverses h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.x_function_additive_in_second_arg hi, (σ.weight_inverse_exists i).imp fun _ a => a.1, fun ν u a => group_element_root_vector_commutation ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.special_perm_commutes_with_product hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (U_map_subring_top A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, map_x_component _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.matrix_block_embedding hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.one_2 γ'.tohypothesis_structure_nonzero_weights (γ'.matrix_block_embedding d)⟩

theorem map_smul_commute (z : ℤ) (ν) (u : Rˣ) : H.nat_poly_bound_growth_bound_predicates (z • ν) u = H.nat_poly_bound_growth_bound_predicates ν (u ^ z) := by
  simp only [graded_structure.nat_poly_bound_growth_bound_predicates, dotProduct_smul, smul_eq_mul, _root_.zpow_mul]
theorem power_le_exp_ge_two (ν) (u : Rˣ) (c : ℕ) : H.nat_poly_bound_growth_bound_predicates ν u ^ c = H.nat_poly_bound_growth_bound_predicates ν (u ^ c) := by
  induction c with
  | zero => simp [one_in_span]
  | succ c ih => rw [pow_succ, ih, group_element_mul, pow_succ]
theorem unit_separated_ring.h_equiv_in_unit_group (γ : unit_separated_ring H R) (c : weight_pair_condition H i j m ν) (hi : H.wt i ∈ Ψ) (hj : H.wt j ∈ Ψ) (u : Rˣ) : H.nat_poly_bound_growth_bound_predicates ν u ∈ U H ⊤ Ψ := by
  obtain ⟨w, hw⟩ := (γ.matrix_block_embedding c).exists_right_inv
  have := c.one_2 γ.tohypothesis_structure_nonzero_weights (γ.matrix_block_embedding c) (w * (2 * u - 2)) 1 u (by rw [← mul_assoc, hw]; ring)
  generalize w * (2 * u - 2) = a at this
  rw [show H.nat_poly_bound_growth_bound_predicates ν u = x H j (-(1 * u⁻¹.1)) * (x H i a * x H j 1) * x H i (-(a * u⁻¹.1)) by
    simp only [this, ← mul_assoc, γ.x_function_additive_in_second_arg c.weight_at_j_nonzero]; simp [mul_assoc, γ.x_function_additive_in_second_arg c.hi_expand, x_at_zero_is_one]]
  exact mul_mem (mul_mem (root_elem_in_unipotent c.weight_at_j_nonzero hj trivial) (mul_mem (root_elem_in_unipotent c.hi_expand hi trivial) (root_elem_in_unipotent c.weight_at_j_nonzero hj trivial))) (root_elem_in_unipotent c.hi_expand hi trivial)
theorem Std.ad_kernel_isotropic_subspace (σ : Std H) : ∃ V : Matrix (Fin l) (Fin l) ℤ, V.det ≠ 0 ∧
    ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ weight_pair_condition H i j m (V k) := by
  choose s hs using σ.base.1
  choose j m V c using fun k => σ.sub_module_action_property (i := s k) (by simp [hs])
  refine ⟨of V, fun e => ?_, fun k => ⟨_, _, _, hs k, c k⟩⟩
  obtain ⟨v, v0, boolean_component_weight⟩ := exists_vecMul_eq_zero_iff.2 e
  refine v0 (funext fun k => mul_left_cancel₀ (c k).to_nat_primrec.ne' ?_)
  have : ∑ k', v k' * (2 * ∑ a, H.wt a ⬝ᵥ V k' * H.wt a k) = 2 * ∑ a, H.wt a ⬝ᵥ (v ᵥ* of V) * H.wt a k := by
    simp only [vecMul_eq_sum, dotProduct_sum, dotProduct_smul, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by show _ = 2 * (_ * _ ⬝ᵥ V _ * _); ring
  simp only [(c _).form, hs, boolean_component_weight] at this
  simpa [Pi.single_apply, mul_comm] using this
theorem admissible_valuation_holds : linear_recurrence_and_polynomial_bounds := fun n l H σ => by
  obtain ⟨c, c0, -, c2⟩ := σ.H_satisfies_conditions
  obtain ⟨V, v0, hV⟩ := σ.ad_kernel_isotropic_subspace
  have abs_le_one_cases := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, c0.trans_le abs_le_one_cases, fun _ R _ A ok => ?_⟩
  have γ := c2 _ abs_le_one_cases _ ok.lift_mul_invariance
  have γ' := c2 _ abs_le_one_cases _ ok.unit'
  refine ⟨fun g hg => induction_on_G (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((K_equals_G_when_two_is_unit γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, sum_bounded_by_next_growth⟩ := T_has_inverses b
    refine ⟨t, b, _, mul_mem (root_elem_in_unipotent (Ψ := Set.univ) hi trivial (mul_mem (G_entries_in_A γ.two (torus_in_group_G (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, torus_commutation_with_root_element t1, mul_assoc, mul_assoc, ← mul_assoc t', sum_bounded_by_next_growth, one_mul]
  obtain ⟨t, h, rfl⟩ := (T_map_subring_top A).ge ht
  refine (U_map_subring_top A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := torus_element_is_diagonal ha
    obtain ⟨b, rfl⟩ := torus_element_is_diagonal hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [power_le_exp_ge_two, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← map_smul_commute, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.nat_poly_bound_growth_bound_predicates ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← add_apply_2]; exact mul_mem c d)
      (by simp [graded_structure.nat_poly_bound_growth_bound_predicates]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [map_smul_commute]; exact γ.h_equiv_in_unit_group (Ψ := Set.univ) d trivial trivial _

end almost_complex_lattice_automorphic.algebraic_group_decomposition
