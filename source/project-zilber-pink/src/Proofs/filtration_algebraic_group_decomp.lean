import Proofs.adjoint_map_properties_2
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
variable {S : Set (Fin l → ℤ)} {ν : Fin l → ℤ} {j k : ℕ} {M M' g : sq_matrix n R}

variable (H) in
def F (s : List (Fin n)) (a : vec_2 n R) : sq_matrix n R := (s.map fun i => x H i (a i)).prod
theorem mem_filter_decreasing (h : M ∈ approx_condition_A H R (tower_10_pow_100 S ν k)) (e : j ≤ k) : M ∈ approx_condition_A H R (tower_10_pow_100 S ν j) :=
  weight_support_monotone h fun _ a => ⟨a.1, (Int.ofNat_le.2 e).trans_lt a.2⟩
theorem filtration_element_nonzero_algebraic_group_decomposition {v} (h : v ∈ tower_10_pow_100 S ν k) : v ≠ 0 := fun e => by have := h.2; rw [e, zero_dotProduct] at this; omega
theorem mem_all_levels_implies_zero (h : ∀ k, M ∈ approx_condition_A H R (tower_10_pow_100 S ν k)) : M = 0 := Matrix.ext fun i j =>
  h ((H.wt i - H.wt j) ⬝ᵥ ν).toNat i j fun a => a.2.not_ge (Int.self_le_toNat _)
theorem one_in_subgroup : parabolic_automorphism_structure H.L (1 : sq_matrix n R) := fun y => by simp
section
variable (hS : ∀ v ∈ S, ∀ w ∈ S, v + w ∈ S)
include hS
theorem product_in_filtration_algebraic_group_decomposition (h : M ∈ approx_condition_A H R (tower_10_pow_100 S ν j)) (h' : M' ∈ approx_condition_A H R (tower_10_pow_100 S ν k)) : M * M' ∈ approx_condition_A H R (tower_10_pow_100 S ν (j + k + 1)) :=
  weight_support_mul h h' fun v a w b => ⟨hS v a.1 w b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩
variable (H R ν) in
def good_action_structure : Submonoid (sq_matrix n R) where
  carrier := {g | parabolic_automorphism_structure H.L g ∧ g - 1 ∈ approx_condition_A H R (tower_10_pow_100 S ν 0)}
  one_mem' := ⟨one_in_subgroup, by simp⟩
  mul_mem' := fun {a b} x y => ⟨x.1.mul y.1, by
    rw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by noncomm_ring]
    exact add_mem (add_mem (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition hS x.2 y.2) (by omega)) x.2) y.2⟩
theorem hypothesis_structure_nonzero_weights.generator_in_augmentation (γ : hypothesis_structure_nonzero_weights H R) {i} (h : H.wt i ∈ tower_10_pow_100 S ν 0) (a : R) : x H i a ∈ good_action_structure H R ν hS := ⟨γ.x_in_root_space (filtration_element_nonzero_algebraic_group_decomposition h) a, by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (ad_single_in_weight_support h)) (Submodule.smul_mem _ _ (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition hS (ad_single_in_weight_support h) (ad_single_in_weight_support h)) (by omega)))⟩
variable (γ : hypothesis_structure_nonzero_weights H R) {s : List (Fin n)}
include γ
theorem hypothesis_structure_nonzero_weights.monomial_in_augmentation_invertible (h : ∀ i ∈ s, H.wt i ∈ tower_10_pow_100 S ν 0) (a : vec_2 n R) :
    F H s a ∈ good_action_structure H R ν hS ∧ ∃ g ∈ good_action_structure H R ν hS, g * F H s a = 1 := by
  induction s with
  | nil => exact ⟨one_mem _, 1, one_mem _, one_mul _⟩
  | cons i s ih =>
    obtain ⟨h1, g, h2, h3⟩ := ih fun j b => h j (List.mem_cons_of_mem _ b)
    have hi := h i List.mem_cons_self
    refine ⟨mul_mem (γ.generator_in_augmentation hS hi _) h1, _, mul_mem h2 (γ.generator_in_augmentation hS hi (-a i)), ?_⟩
    show _ * (x H i (a i) * F H s a) = 1
    rw [mul_assoc, ← mul_assoc (x H i _), γ.x_function_additive_in_second_arg (filtration_element_nonzero_algebraic_group_decomposition hi), neg_add_cancel, x_at_zero_is_one, one_mul, h3]
theorem hypothesis_structure_nonzero_weights.perturbation_filtration (h : ∀ i ∈ s, H.wt i ∈ tower_10_pow_100 S ν 0) (a : vec_2 n R) {y : vec_2 n R} (hy : ∀ i, H.wt i ∉ tower_10_pow_100 S ν k → y i = 0) :
    F H s (a + y) - F H s a ∈ approx_condition_A H R (tower_10_pow_100 S ν k) ∧
      F H s (a + y) - F H s a - (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum ∈ approx_condition_A H R (tower_10_pow_100 S ν (k + 1)) := by
  induction s with
  | nil => simp [F]
  | cons i s ih =>
    have hs := fun j b => h j (List.mem_cons_of_mem _ b)
    obtain ⟨h1, h2⟩ := ih hs
    have hi := h i List.mem_cons_self
    obtain ⟨h3, h4⟩ : y i • ad H.L R (Pi.single i 1) ∈ approx_condition_A H R (tower_10_pow_100 S ν k) ∧
        x H i (a i + y i) - x H i (a i) - y i • ad H.L R (Pi.single i 1) ∈ approx_condition_A H R (tower_10_pow_100 S ν (k + 1)) := by
      by_cases b : H.wt i ∈ tower_10_pow_100 S ν k
      · refine ⟨Submodule.smul_mem _ _ (ad_single_in_weight_support b), ?_⟩
        rw [show x H i (a i + y i) - x H i (a i) - y i • ad H.L R (Pi.single i 1) =
          (Ring.inverse 2 * ((a i + y i) ^ 2 - a i ^ 2)) • (ad H.L R (Pi.single i 1) * ad H.L R (Pi.single i 1)) by
            rw [x, x, pow_two (ad H.L R (Pi.single i 1))]; generalize ad H.L R (Pi.single i 1) * ad H.L R (Pi.single i 1) = Q; generalize ad H.L R (Pi.single i 1) = P; module]
        exact Submodule.smul_mem _ _ (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition hS (ad_single_in_weight_support b) (ad_single_in_weight_support hi)) (by omega))
      · simp [hy i b]
    have h5 := add_mem (mem_filter_decreasing h4 k.le_succ) h3
    rw [sub_add_cancel] at h5
    have reduction_coordinate_height_dichotomy := add_mem (product_in_filtration_algebraic_group_decomposition hS h5 (γ.monomial_in_augmentation_invertible hS hs (a + y)).1.2) (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition hS (γ.generator_in_augmentation hS hi (a i)).2 h1) (show k + 0 + 1 ≤ _ by omega))
    simp only [F, List.map_cons, List.prod_cons, List.sum_cons, Pi.add_apply] at *
    exact ⟨by convert add_mem (add_mem (mem_filter_decreasing reduction_coordinate_height_dichotomy (by omega)) h5) h1 using 1; noncomm_ring,
      by convert add_mem (add_mem (mem_filter_decreasing reduction_coordinate_height_dichotomy (by omega)) h4) h2 using 1; noncomm_ring⟩
theorem hypothesis_structure_nonzero_weights.mem_open_map_mul (nd : s.Nodup) (h : ∀ i, i ∈ s ↔ H.wt i ∈ tower_10_pow_100 S ν 0) (hg : g ∈ good_action_structure H R ν hS) :
    ∃! a : vec_2 n R, (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  have h1 := fun i => (h i).1
  have submatrix_2 : ∀ y : vec_2 n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, ad_linear_expansion]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  refine existsUnique_of_exists_of_unique ?_ fun a b ⟨a1, a2⟩ ⟨bound_iterated, k_leq_R_bound⟩ => ?_
  · have : ∀ k, ∃ a : vec_2 n R, (∀ i, i ∉ s → a i = 0) ∧ g - F H s a ∈ approx_condition_A H R (tower_10_pow_100 S ν k) := fun k => by
      induction k with
      | zero => exact ⟨0, fun _ _ => rfl, sub_sub_sub_cancel_right g _ 1 ▸ sub_mem hg.2 (γ.monomial_in_augmentation_invertible hS h1 0).1.2⟩
      | succ k ih =>
        obtain ⟨a, a1, a2⟩ := ih
        obtain ⟨-, u, u1, double_submodule_via_product⟩ := γ.monomial_in_augmentation_invertible hS h1 a
        have triple_product_of_t_minus_one_is_zero := mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition hS u1.2 a2) (show k + 1 ≤ _ by omega)
        obtain ⟨y, one_le_y_x, y2⟩ := filtered_weight_support_decomposition γ (by
          rw [sub_mul, one_mul, sub_add_cancel, mul_sub, double_submodule_via_product, add_sub_cancel]; exact u1.1.mul hg.1)
          (add_mem (mem_filter_decreasing triple_product_of_t_minus_one_is_zero k.le_succ) a2)
        have h_zero_set_cover : ∀ i, i ∉ s → y i = 0 := fun i b => γ.support_function_set (mem_filter_decreasing one_le_y_x k.zero_le) (mt (h i).2 b)
        refine ⟨a + y, fun i b => by simp [a1 i b, h_zero_set_cover i b], ?_⟩
        convert sub_mem (sub_mem y2 triple_product_of_t_minus_one_is_zero) (γ.perturbation_filtration hS h1 a fun i => γ.support_function_set one_le_y_x).2 using 1
        rw [submatrix_2 y h_zero_set_cover]; abel
    obtain ⟨a, a1, a2⟩ := this (Finset.univ.sup fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ν).toNat)
    exact ⟨a, a1, sub_eq_zero.1 (Matrix.ext fun i j => a2 i j fun c => c.2.not_ge ((Int.self_le_toNat _).trans
      (Int.ofNat_le.2 (Finset.le_sup (f := fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ν).toNat) (Finset.mem_univ (i, j))))))⟩
  · obtain ⟨y, rfl⟩ : ∃ y, b = a + y := ⟨b - a, by simp⟩
    have h_zero_set_cover : ∀ i, i ∉ s → y i = 0 := fun i c => by simpa [a1 i c] using bound_iterated i c
    rw [γ.inj (y := y) (mem_all_levels_implies_zero (H := H) (S := S) (ν := ν) ?_), add_zero]
    intro k
    induction k with
    | zero => exact ad_vanishing_in_weight_support fun i c => h_zero_set_cover i (mt (h i).1 c)
    | succ k ih =>
      have := (γ.perturbation_filtration hS h1 a fun i => γ.support_function_set ih).2
      rwa [← a2, ← k_leq_R_bound, sub_self, zero_sub, submatrix_2 y h_zero_set_cover, neg_mem_iff] at this
theorem hypothesis_structure_nonzero_weights.augmentation_equals_unipotent : good_action_structure H R ν hS = U H ⊤ (tower_10_pow_100 S ν 0) := by
  classical
  refine le_antisymm (fun g hg => ?_) (Submonoid.closure_le.2 (by rintro _ ⟨i, -, b, a, -, rfl⟩; exact γ.generator_in_augmentation hS b a))
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.mem_open_map_mul hS (Finset.univ.filter fun i => H.wt i ∈ tower_10_pow_100 S ν 0).nodup_toList (by simp) hg
  refine list_prod_mem fun _ b => ?_
  obtain ⟨i, c, rfl⟩ := List.mem_map.1 b
  have d := (Finset.mem_filter.1 (Finset.mem_toList.1 c)).2
  exact Submonoid.subset_closure ⟨i, filtration_element_nonzero_algebraic_group_decomposition d, d, _, trivial, rfl⟩
end

theorem is_unit_mod_p_adic {c : ℕ} (h : IsUnit (c.factorial : R)) {m : ℤ} (m0 : m ≠ 0) (hm : m.natAbs ≤ c) : IsUnit (m : R) :=
  isUnit_of_dvd_unit (by exact_mod_cast Int.cast_dvd_cast (α := R) _ _ (Int.natAbs_dvd.1
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 m0) hm)))) h
theorem det_ring_hom_coe_int : (transpose_relation H.L R).det = ((transpose_relation H.L ℤ).det : R) := by
  rw [Int.cast_det]; rfl
theorem Std.h_mu_property (σ : Std H) {c : ℕ} (hc : (almost_complex_lattice_automorphic.transpose_relation H.L ℤ).det.natAbs + 3 ≤ c) (h : IsUnit (c.factorial : R)) : hypothesis_structure_nonzero_weights H R :=
  ⟨by exact_mod_cast is_unit_mod_p_adic h (m := 2) (by norm_num) (by omega), by exact_mod_cast is_unit_mod_p_adic h (m := 3) (by norm_num) (by omega),
    det_ring_hom_coe_int (H := H) (R := R) ▸ is_unit_mod_p_adic h (fun e => σ.transpose_relation (by rw [det_ring_hom_coe_int, e, Int.cast_zero])) (by omega), fun i hi => by
      have := congrArg (Int.castRingHom R).mapMatrix (σ.uniform_ball i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from ad_single_basis_image i] at this
      rw [ad_single_basis_image]; exact this⟩
theorem base_change_data.lift_mul_invariance {c : ℕ} {A : Subring R} (h : base_change_data c A) : IsUnit (c.factorial : A) :=
  let ⟨b, h1, h2⟩ := h; IsUnit.of_mul_eq_one_right ⟨b, h1⟩ (Subtype.ext (by simpa using h2))
theorem base_change_data.unit' {c : ℕ} {A : Subring R} (h : base_change_data c A) : IsUnit (c.factorial : R) :=
  let ⟨b, _, h2⟩ := h; IsUnit.of_mul_eq_one_right b h2

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_x_component (h : IsUnit (2 : R)) (i) (a : R) : φ.mapMatrix (x H i a) = x H i (φ a) := by
  have e : φ.mapMatrix (ad H.L R (Pi.single i 1)) = ad H.L R' (Pi.single i 1) := by rw [ad_single_basis_image, ad_single_basis_image]; ext; simp
  have s : ∀ (b : R) (M : sq_matrix n R), φ.mapMatrix (b • M) = φ b • φ.mapMatrix M := fun b M => by ext; simp
  rw [x, x, map_add, map_add, map_one, s, s, map_pow, e, map_mul, map_pow, show φ (Ring.inverse 2) = Ring.inverse 2 from
    (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (map_ofNat φ 2 ▸ h.map φ)).2 (by
      rw [← map_ofNat φ 2, ← map_mul, Ring.inverse_mul_cancel _ h, map_one]) |>.trans (one_mul _)]
theorem phi_map_matrix_commutes (ν) (u : Rˣ) : φ.mapMatrix (H.nat_poly_bound_growth_bound_predicates ν u) = H.nat_poly_bound_growth_bound_predicates ν (Units.map φ u) := by
  rw [RingHom.mapMatrix_apply, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_map (map_zero φ), graded_structure.nat_poly_bound_growth_bound_predicates]
  simp only [← map_zpow]; rfl
end
theorem U_map_subring_top (A : Subring R) (h : IsUnit (2 : A)) (Ψ) : (U H (⊤ : Subring A) Ψ).map A.subtype.mapMatrix = U H A Ψ := by
  refine (MonoidHom.map_mclosure _ _).trans (congrArg _ (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨i, a1, a2, a, -, rfl⟩, rfl⟩; exact ⟨i, a1, a2, a, a.2, map_x_component _ h i a⟩
  · rintro ⟨i, a1, a2, a, a3, rfl⟩; exact ⟨_, ⟨i, a1, a2, ⟨a, a3⟩, trivial, rfl⟩, map_x_component _ h i _⟩
theorem T_map_subring_top (A : Subring R) : (T H (⊤ : Subring A)).map A.subtype.mapMatrix = T H A := by
  refine (MonoidHom.map_mclosure _ _).trans (congrArg _ (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨ν, u, -, -, rfl⟩, rfl⟩; exact ⟨ν, _, u.1.2, u⁻¹.1.2, phi_map_matrix_commutes _ ν u⟩
  · rintro ⟨ν, u, a1, a2, rfl⟩
    exact ⟨_, ⟨ν, ⟨⟨_, a1⟩, ⟨_, a2⟩, Subtype.ext u.3, Subtype.ext u.4⟩, trivial, trivial, rfl⟩, phi_map_matrix_commutes _ ν _⟩
theorem G_map_subring_top (A : Subring R) (h : IsUnit (2 : A)) (Λ) : (G H Λ (⊤ : Subring A)).map A.subtype.mapMatrix = G H Λ A := by
  rw [G, Submonoid.map_sup, T_map_subring_top, U_map_subring_top A h, G]

theorem matrix_nilpotent_two_implies_periodic_instance : jet_uniqueness_up_to_twist := fun n l H σ => ⟨_, Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.h_mu_property le_rfl ok.lift_mul_invariance
  have γ' := σ.h_mu_property le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (U_map_subring_top A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.mem_open_map_mul hS nd hs ((γ.augmentation_equals_unipotent hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_x_component _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.mem_open_map_mul hS nd hs (γ'.monomial_in_augmentation_invertible hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
