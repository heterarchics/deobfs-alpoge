import Proofs.poly_exp_group_element
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

variable (H R) in
structure graded_hopf_algebra_structure : Prop extends hypothesis_structure_nonzero_weights H R where
  constant_direction_field : Std H
  matrix_block_embedding : ∀ i j, H.wt i ≠ 0 → H.wt i + H.wt j = 0 → ∃ m ν, weight_pair_condition H i j m ν ∧ IsUnit (m : R)
  sep : ∀ a b k, H.wt a k - H.wt b k ≠ 0 → IsUnit ((H.wt a k - H.wt b k : ℤ) : R)
  str : ∀ i a b, H.L.c i a b ≠ 0 → IsUnit ((H.L.c i a b : ℤ) : R)
theorem graded_hopp_exists_for_large_factorial (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → graded_hopf_algebra_structure H R := by
  choose m ν hc using fun p : {p : Fin n × Fin n // H.wt p.1 ≠ 0 ∧ H.wt p.1 + H.wt p.2 = 0} => σ.matrix_block_embedding p.2.1 p.2.2
  obtain ⟨c1, h1⟩ := Finite.exists_le fun p => (m p).natAbs
  obtain ⟨c2, h2⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin l => (H.wt p.1 p.2.2 - H.wt p.2.1 p.2.2).natAbs
  obtain ⟨abs_le_one_cases, h3⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin n => (H.L.c p.1 p.2.1 p.2.2).natAbs
  exact ⟨(almost_complex_lattice_automorphic.transpose_relation H.L ℤ).det.natAbs + 3 + c1 + c2 + abs_le_one_cases, fun c hk R _ h => ⟨σ.h_mu_property (by omega) h, σ,
    fun i j a b => ⟨_, _, hc ⟨(i, j), a, b⟩, is_unit_mod_p_adic h (hc _).ne ((h1 _).trans (by omega))⟩,
    fun a b k e => is_unit_mod_p_adic h e ((h2 (a, b, k)).trans (by omega)), fun i a b e => is_unit_mod_p_adic h e ((h3 (i, a, b)).trans (by omega))⟩⟩
theorem graded_hopf_algebra_structure.map (γ : graded_hopf_algebra_structure H R) {R' : Type} [CommRing R'] (φ : R →+* R') : graded_hopf_algebra_structure H R' := by
  have k : ∀ {z : ℤ}, IsUnit (z : R) → IsUnit (z : R') := fun h => by simpa using h.map φ
  refine ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, ?_, fun i hi => ?_⟩, γ.constant_direction_field,
    fun i j a b => let ⟨m, ν, c, d⟩ := γ.matrix_block_embedding i j a b; ⟨m, ν, c, k d⟩, fun a b s e => k (γ.sep a b s e), fun a b s e => k (γ.str a b s e)⟩
  · rw [det_ring_hom_coe_int]; exact k (det_ring_hom_coe_int (H := H) (R := R) ▸ γ.transpose_relation)
  · have := congrArg (Int.castRingHom R').mapMatrix (γ.constant_direction_field.uniform_ball i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from ad_single_basis_image i] at this
    rw [ad_single_basis_image]; exact this
theorem weight_inverse_exists (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 := (σ.weight_inverse_exists i).imp fun _ h => h.1
theorem weight_dot_product_negation (e : H.wt i + H.wt j = 0) (ν) : H.wt j ⬝ᵥ ν = -(H.wt i ⬝ᵥ ν) := by rw [eq_neg_of_add_eq_zero_right e, neg_dotProduct]
theorem wt_sum_zero_mem_of_mem (e : H.wt i + H.wt j = 0) (h : H.wt i ∈ Λ) : H.wt j ∈ Λ := by rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem h
theorem wt_sum_zero_ne_zero (e : H.wt i + H.wt j = 0) (h : H.wt i ≠ 0) : H.wt j ≠ 0 := fun a => h (by simpa [a] using e)
theorem wt_dot_nu_ne_zero_implies_wt_ne_zero (h : H.wt i ⬝ᵥ ν ≠ 0) : H.wt i ≠ 0 := fun a => h (by rw [a, zero_dotProduct])
theorem teichmuller_downward (c : weight_pair_condition H i j m ν) {a} (h : 0 < H.wt a ⬝ᵥ ν) : ∃ b, H.L.c i a b ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.commutator_x a) a
  have z : ∀ b, H.L.c i b a = 0 := fun b => by_contra fun f => by
    have := (c.extract_witness_from_existential_bounded_field_degree_framework b).2; rw [H.to_onnf_abbrev _ _ _ f, add_dotProduct, c.two] at this; omega
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply_eq] at this
  simp [e, z, c.ne, h.ne'] at this
theorem mid (c : weight_pair_condition H i j m ν) : ∃ a, H.L.c i a j ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.commutator_x i) i
  rw [H.L.jac, Finset.sum_eq_zero fun k _ => by rw [e, zero_smul], Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq,
    c.two] at this
  simp [c.ne] at this
theorem wt_zero_entry_forces_equal_nonzero (hi : H.wt i = 0) {a b} (h : H.L.c i a b ≠ 0) : a = b ∧ H.wt a ≠ 0 := by
  have k : ∀ {i a b}, H.wt i = 0 → H.L.c i a b ≠ 0 → a = b := fun {i a b} hi h => by_contra fun e => h (by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (H.torus_is_cartan_subalgebra i b hi)
    simpa [ad_single_basis_image, e, eq_comm] using congrFun ht a)
  obtain rfl := k hi h
  refine ⟨rfl, fun e => ?_⟩
  obtain rfl := k e (a := a) (b := i) fun f => h (by rw [H.L.alt, f, neg_zero])
  have := H.L.alt a a a
  omega
theorem ad_single_mul_single_eq_zero (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [ad_single_basis_image, show H.L.c i a i = 0 by omega]
theorem vec_single_of_vanishing (h : ∀ a, a ≠ i → g a j = 0) : g *ᵥ Pi.single j 1 = g i j • (Pi.single i 1 : vec_2 n R) := funext fun a => by
  by_cases e : a = i
  · simp [e]
  · simp [e, h a e]
theorem diagonal_mul_single_eq_smul (d : Fin n → R) (i) : diagonal d *ᵥ Pi.single i 1 = d i • (Pi.single i 1 : vec_2 n R) := by
  rw [vec_single_of_vanishing (g := diagonal d) (i := i) fun a h => diagonal_apply_ne _ h, diagonal_apply_eq]

def prod_pow_units (u : Fin l → Rˣ) (v : Fin l → ℤ) : Rˣ := ∏ k, u k ^ v k
variable {u : Fin l → Rˣ}
theorem prod_pow_units_add (u : Fin l → Rˣ) (v w) : prod_pow_units u (v + w) = prod_pow_units u v * prod_pow_units u w := by simp [prod_pow_units, _root_.zpow_add, Finset.prod_mul_distrib]
theorem prod_pow_units_at_zero_equals_one (u : Fin l → Rˣ) : prod_pow_units u 0 = 1 := by simp [prod_pow_units]
theorem prod_pow_units_mul (u u' : Fin l → Rˣ) (v) : prod_pow_units (u * u') v = prod_pow_units u v * prod_pow_units u' v := by simp [prod_pow_units, mul_zpow, Finset.prod_mul_distrib]
theorem prod_pow_units_single (u : Fin l → Rˣ) (k) : prod_pow_units u (Pi.single k 1) = u k := by
  rw [prod_pow_units, Finset.prod_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
theorem prod_pow_units_mem_subgroup {S : Subgroup Rˣ} (h : ∀ k, u k ∈ S) (v) : prod_pow_units u v ∈ S := prod_mem fun k _ => zpow_mem (h k) _
theorem prod_pow_const_eq_dot (ν v : Fin l → ℤ) (w : Rˣ) : prod_pow_units (fun k => w ^ ν k) v = w ^ (v ⬝ᵥ ν) := by
  have : ∀ (s : Finset (Fin l)) (f : Fin l → ℤ), w ^ (∑ k ∈ s, f k) = ∏ k ∈ s, w ^ f k := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]
  simp only [prod_pow_units, dotProduct, this, ← _root_.zpow_mul, mul_comm]
variable (H) in
def diagonal_torus_element_root_group_frobenius (u : Fin l → Rˣ) : sq_matrix n R := diagonal fun a => (prod_pow_units u (H.wt a) : R)
theorem diagonal_mul_2 (u u' : Fin l → Rˣ) : diagonal_torus_element_root_group_frobenius H u * diagonal_torus_element_root_group_frobenius H u' = diagonal_torus_element_root_group_frobenius H (u * u') := by simp [diagonal_torus_element_root_group_frobenius, prod_pow_units_mul]
theorem diagonal_one_root_group_frobenius : diagonal_torus_element_root_group_frobenius H (1 : Fin l → Rˣ) = 1 := by simp [diagonal_torus_element_root_group_frobenius, prod_pow_units]
theorem diagonal_inv (u : Fin l → Rˣ) : diagonal_torus_element_root_group_frobenius H u * diagonal_torus_element_root_group_frobenius H u⁻¹ = 1 := by rw [diagonal_mul_2, mul_inv_cancel, diagonal_one_root_group_frobenius]
theorem diagonal_of_coroot (ν) (w : Rˣ) : H.nat_poly_bound_growth_bound_predicates ν w = diagonal_torus_element_root_group_frobenius H fun k => w ^ ν k := by simp only [graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_torus_element_root_group_frobenius, prod_pow_const_eq_dot]
theorem mem_torus_iff_diagonal : g ∈ T H A ↔ ∃ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) ∧ g = diagonal_torus_element_root_group_frobenius H u := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold T at h
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨ν, w, a, b, rfl⟩ := h
      exact ⟨_, fun k => zpow_mem (show w ∈ A.toSubmonoid.units from ⟨a, b⟩) _, diagonal_of_coroot ν w⟩
    | one => exact ⟨1, fun _ => one_mem _, diagonal_one_root_group_frobenius.symm⟩
    | mul _ _ _ _ a b =>
      obtain ⟨u, a, rfl⟩ := a
      obtain ⟨v, b, rfl⟩ := b
      exact ⟨u * v, fun k => mul_mem (a k) (b k), diagonal_mul_2 u v⟩
  · rintro ⟨u, h, rfl⟩
    have : ∀ s : Finset (Fin l), (diagonal fun a => ((∏ k ∈ s, u k ^ H.wt a k : Rˣ) : R)) ∈ T H A := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using one_mem _
      | cons k s _ ih =>
        have m : H.nat_poly_bound_growth_bound_predicates (Pi.single k 1) (u k) ∈ T H A := Submonoid.subset_closure ⟨Pi.single k 1, u k, (h k).1, (h k).2, rfl⟩
        convert mul_mem m ih using 1
        simp only [graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_mul_diagonal, Finset.prod_cons, Units.val_mul, dotProduct_single, mul_one]
    exact this _
theorem diagonal_in_full_torus (u : Fin l → Rˣ) : diagonal_torus_element_root_group_frobenius H u ∈ T H (⊤ : Subring R) := mem_torus_iff_diagonal.2 ⟨u, fun _ => ⟨trivial, trivial⟩, rfl⟩
theorem diagonal_commutes_with_root_vec (u : Fin l → Rˣ) (i) : diagonal_torus_element_root_group_frobenius H u * ad H.L R (Pi.single i 1) = (prod_pow_units u (H.wt i) : R) • (ad H.L R (Pi.single i 1) * diagonal_torus_element_root_group_frobenius H u) := by
  rw [ad_single_basis_image]; ext a b
  by_cases e : H.L.c i a b = 0
  · simp [diagonal_torus_element_root_group_frobenius, e]
  · simp only [diagonal_torus_element_root_group_frobenius, diagonal_mul, mul_diagonal, Matrix.smul_apply, H.to_onnf_abbrev _ _ _ e, prod_pow_units_add, Units.val_mul, smul_eq_mul]; ring
theorem diagonal_conjugates_root_elem (u : Fin l → Rˣ) (i) (a : R) : diagonal_torus_element_root_group_frobenius H u * x H i a = x H i (prod_pow_units u (H.wt i) * a) * diagonal_torus_element_root_group_frobenius H u := ad_commutation_implies_root_vector_relation (diagonal_commutes_with_root_vec u i) a
theorem root_elem_times_diagonal (u : Fin l → Rˣ) (i) (a : R) : x H i a * diagonal_torus_element_root_group_frobenius H u = diagonal_torus_element_root_group_frobenius H u * x H i ((prod_pow_units u (H.wt i))⁻¹.1 * a) := by
  rw [diagonal_conjugates_root_elem, Units.mul_inv_cancel_left]
theorem diagonal_is_weyl_group_element (u : Fin l → Rˣ) : parabolic_automorphism_structure H.L (diagonal_torus_element_root_group_frobenius H u) := of_commute_condition fun i => by
  rw [diagonal_commutes_with_root_vec, diagonal_torus_element_root_group_frobenius, diagonal_mul_single_eq_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc]

theorem root_elem_in_unipotent {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Ψ) (ha : a ∈ A) : x H i a ∈ U H A Ψ := Submonoid.subset_closure ⟨i, h, h', a, ha, rfl⟩
theorem unipotent_weight_subset (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ ker_cod_restrict) : g ∈ U H A ker_cod_restrict :=
  (show U H A Ψ ≤ U H A ker_cod_restrict from Submonoid.closure_mono fun _ ⟨i, a, b, c⟩ => ⟨i, a, h i a b, c⟩) hg
theorem unipotent_in_positive_group (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) : g ∈ p_adic_field_data H Λ A ν := unipotent_weight_subset hg h
theorem torus_in_group_G (h : g ∈ T H A) : g ∈ G H Λ A := (le_sup_left : T H A ≤ T H A ⊔ U H A Λ) h
theorem root_elem_in_group_G {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Λ) (ha : a ∈ A) : x H i a ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (root_elem_in_unipotent h h' ha)
theorem mem_G_of_mem_G_prime (h : g ∈ p_adic_field_data H Λ A ν) : g ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (unipotent_weight_subset h fun _ _ a => a.1)
theorem x_mem_G_prime {a : R} (h' : H.wt i ∈ Λ) (h : 0 < H.wt i ⬝ᵥ ν) (ha : a ∈ A) : x H i a ∈ p_adic_field_data H Λ A ν :=
  root_elem_in_unipotent (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) (wt_dot_nu_ne_zero_implies_wt_ne_zero h.ne') ⟨h', h⟩ ha
theorem induction_on_U {P : sq_matrix n R → Prop} (o : P 1) (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, P (x H i a))
    (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ U H A Ψ) : P g := by
  let S : Submonoid (sq_matrix n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, o⟩
  have : U H A Ψ ≤ S := Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d)
  exact this h
theorem induction_on_G {P : sq_matrix n R → Prop} (t : ∀ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) → P (diagonal_torus_element_root_group_frobenius H u))
    (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, P (x H i a)) (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ G H Λ A) : P g := by
  let S : Submonoid (sq_matrix n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, by
    show P 1; rw [← diagonal_one_root_group_frobenius (H := H)]; exact t 1 fun _ => one_mem _⟩
  have : G H Λ A ≤ S := sup_le (fun _ h => by obtain ⟨u, a, rfl⟩ := mem_torus_iff_diagonal.1 h; exact t u a)
    (Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d))
  exact this h
theorem G_monotone_in_A {A' : Subring R} (k : A ≤ A') (h : g ∈ G H Λ A) : g ∈ G H Λ A' :=
  induction_on_G (P := (· ∈ G H Λ A')) (fun u a => torus_in_group_G (mem_torus_iff_diagonal.2 ⟨u, fun s => ⟨k (a s).1, k (a s).2⟩, rfl⟩)) (fun _ a b _ c => root_elem_in_group_G a b (k c))
    (fun _ _ => mul_mem) h
theorem conjugation_into_submonoid (S : Submonoid (sq_matrix n R)) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, ∃ y ∈ S, g * x H i a = y * g)
    (hu : g' ∈ U H A Ψ) : ∃ y ∈ S, g * g' = y * g :=
  induction_on_U (P := fun u => ∃ y ∈ S, g * u = y * g) ⟨1, one_mem _, by simp⟩ h (fun a b ⟨y, one_le_y_x, y2⟩ ⟨z, integer_matrix_one, total_scale⟩ =>
    ⟨y * z, mul_mem one_le_y_x integer_matrix_one, by rw [← mul_assoc, y2, mul_assoc, total_scale, mul_assoc]⟩) hu
theorem T_conjugates_U (h : g ∈ T H A) (hu : g' ∈ U H A Ψ) : ∃ y ∈ U H A Ψ, g * g' = y * g := by
  obtain ⟨u, a, rfl⟩ := mem_torus_iff_diagonal.1 h
  exact conjugation_into_submonoid _ (fun i b c d e => ⟨_, root_elem_in_unipotent b c (mul_mem (prod_pow_units_mem_subgroup a _).1 e), diagonal_conjugates_root_elem u i d⟩) hu
theorem T_has_inverses (h : g ∈ T H A) : ∃ g' ∈ T H A, g * g' = 1 := by
  obtain ⟨u, a, rfl⟩ := mem_torus_iff_diagonal.1 h
  exact ⟨_, mem_torus_iff_diagonal.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩, diagonal_inv u⟩
theorem x_mul_neg_x_eq_one (γ : hypothesis_structure_nonzero_weights H R) (h : H.wt i ≠ 0) (a : R) : x H i a * x H i (-a) = 1 := by rw [γ.x_function_additive_in_second_arg h, add_neg_cancel, x_at_zero_is_one]
theorem product_of_inverses {a b a' b' : sq_matrix n R} (h : a * a' = 1) (h' : b * b' = 1) : a * b * (b' * a') = 1 := by
  rw [mul_assoc, ← mul_assoc b, h', one_mul, h]
theorem U_has_inverses (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ U H A Ψ) : ∃ g' ∈ U H A Ψ, g * g' = 1 :=
  induction_on_U (P := fun g => ∃ g' ∈ U H A Ψ, g * g' = 1) ⟨1, one_mem _, one_mul _⟩ (fun _ a b c d => ⟨_, root_elem_in_unipotent a b (neg_mem d), x_mul_neg_x_eq_one γ a c⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, product_of_inverses b d⟩) h
theorem G_has_inverses (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ G H Λ A) : ∃ g' ∈ G H Λ A, g * g' = 1 :=
  induction_on_G (P := fun g => ∃ g' ∈ G H Λ A, g * g' = 1) (fun u a => ⟨_, torus_in_group_G (mem_torus_iff_diagonal.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), diagonal_inv u⟩)
    (fun _ a b c d => ⟨_, root_elem_in_group_G a b (neg_mem d), x_mul_neg_x_eq_one γ a c⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, product_of_inverses b d⟩) h
theorem group_elements_satisfy_homogeneous_degree_bound (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ G H Λ A) : parabolic_automorphism_structure H.L g :=
  induction_on_G (fun u _ => diagonal_is_weyl_group_element u) (fun _ a _ c _ => γ.x_in_root_space a c) (fun _ _ => parabolic_automorphism_structure.mul) h
theorem diagonal_mem (h : 0 ∈ Ψ) (d : Fin n → R) : diagonal d ∈ approx_condition_A H R Ψ := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e] using h)
theorem G_subset (h : g ∈ G H Λ A) : g ∈ approx_condition_A H R Λ :=
  induction_on_G (P := (· ∈ approx_condition_A H R Λ)) (fun _ _ => diagonal_mem (zero_mem Λ) _) (fun i _ b c _ => by
    show x H i c ∈ _
    rw [x, pow_two (ad H.L R (Pi.single i 1))]
    exact add_mem (add_mem (diagonal_mem (zero_mem Λ) _) (Submodule.smul_mem _ _ (ad_single_in_weight_support b)))
      (Submodule.smul_mem _ _ (weight_support_mul (ad_single_in_weight_support b) (ad_single_in_weight_support b) fun _ a _ b => add_mem a b)))
    (fun _ _ a b => weight_support_mul a b fun _ a _ b => add_mem a b) h
theorem G_entries_in_A (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (G_map_subring_top A h2 Λ).ge h
  exact (g a b).2

theorem graded_hopf_algebra_structure.tor (γ : graded_hopf_algebra_structure H R) (h : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (s : g ∈ approx_condition_A H R {0}) (ha : ∀ i, g i i ∈ A) : g ∈ T H A := by
  have s1 : ∀ a b, H.wt a ≠ H.wt b → g a b = 0 := fun a b f => s a b (sub_ne_zero.2 f)
  have s2 : ∀ a b, H.wt a ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one a b z f)
  have cancellation_mod_three : ∀ a b, H.wt b ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one b a z.symm f).symm
  have c0 : ∀ i, H.wt i = 0 → g *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => sub_eq_zero.1 (γ.inj (by
    have d : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
      rw [ad_single_basis_image]; ext a b
      by_cases f : a = b
      · simp [f]
      · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (wt_zero_entry_forces_equal_nonzero hi z).1]
    have z : ∀ a, H.wt a = 0 → H.L.c i a a = 0 := fun a f => by_contra fun z => (wt_zero_entry_forces_equal_nonzero hi z).2 f
    rw [ad_subtractive_simultaneous_diagonalization_lie, h.ad_linear_expansion e, show g * ad H.L R (Pi.single i 1) = ad H.L R (Pi.single i 1) * g from ?_, mul_assoc, e, mul_one, sub_self]
    rw [d]; ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases f : a = b
    · rw [f, mul_comm]
    by_cases f1 : H.wt a = 0
    · by_cases f2 : H.wt b = 0
      · simp [z a f1, z b f2]
      · simp [cancellation_mod_three a b f2 f]
    · simp [s2 a b f1 f]))
  have d0 : ∀ a b, a ≠ b → g a b = 0 := fun a b f => by
    by_cases f2 : H.wt b = 0
    · simpa [f] using congrFun (c0 b f2) a
    · exact cancellation_mod_three a b f2 f
  have d1 : ∀ a, H.wt a = 0 → g a a = 1 := fun a f => by simpa using congrFun (c0 a f) a
  obtain ⟨d, rfl⟩ : ∃ d, g = diagonal d := ⟨fun a => g a a, Matrix.ext fun a b => by
    by_cases f : a = b
    · simp [f]
    · simp [f, d0 a b f]⟩
  simp only [diagonal_apply_eq] at d1 ha
  have mu : ∀ {i a b}, H.L.c i a b ≠ 0 → d a = d i * d b := fun {i a b} f => (γ.str _ _ _ f).mul_left_cancel (by
    have := h (Pi.single i 1)
    rw [diagonal_mul_single_eq_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_single_basis_image] at this
    have := congrFun (congrFun this a) b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, map_apply, diagonal_apply_eq, smul_eq_mul] at this
    linear_combination this)
  have op : ∀ {i j}, H.wt i + H.wt j = 0 → d i * d j = 1 := fun {i j} f => by
    by_cases z : H.wt i = 0
    · rw [d1 i z, d1 j (by simpa [z] using f), one_mul]
    obtain ⟨_, _, c, -⟩ := γ.matrix_block_embedding i j z f
    obtain ⟨a, k⟩ := mid c
    rw [← mu k, d1 a ((H.to_onnf_abbrev _ _ _ k).trans f)]
  choose b hb using γ.constant_direction_field.base.1
  choose o ho using weight_inverse_exists γ.constant_direction_field
  let u : Fin l → Rˣ := fun k => ⟨d (b k), d (o (b k)), op (ho _), (mul_comm _ _).trans (op (ho _))⟩
  have star_pair_index : ∀ {i j}, H.wt i + H.wt j = 0 → d i = prod_pow_units u (H.wt i) → d j = prod_pow_units u (H.wt j) := fun {i j} f k =>
    (prod_pow_units u (H.wt i)).isUnit.mul_left_cancel (by rw [← Units.val_mul, ← prod_pow_units_add, f, prod_pow_units_at_zero_equals_one, ← k, op f, Units.val_one])
  have key : ∀ N : ℕ, ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 < N → d i = prod_pow_units u (H.wt i) := fun N => by
    induction N with
    | zero => exact fun i a c => (c.not_ge (dotProduct_nonneg_of_nonneg a zero_le_one)).elim
    | succ N ih =>
      intro i a c
      by_cases z : H.wt i = 0
      · rw [d1 i z, z, prod_pow_units_at_zero_equals_one, Units.val_one]
      obtain ⟨_, ν, cr, -⟩ := γ.matrix_block_embedding i _ z (ho i)
      obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
        by_contra! f
        have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
        rw [cr.two] at this; omega
      have matrix_right_inverse : 0 < ν k := pos_of_mul_pos_right hk (a k)
      have matrix_left_inverse : 0 < H.wt i k := pos_of_mul_pos_left hk matrix_right_inverse.le
      obtain ⟨s, hs⟩ := teichmuller_downward cr (a := b k) (by rw [hb]; simpa using matrix_right_inverse)
      have e1 := H.to_onnf_abbrev _ _ _ hs
      have e2 : H.wt (o s) = H.wt i - Pi.single k 1 := by rw [eq_neg_of_add_eq_zero_right (ho s), ← hb, e1]; abel
      have := star_pair_index ((add_comm _ _).trans (ho s)) (ih (o s) (fun t => by
        have : 0 ≤ H.wt i t := a t
        rw [e2]
        show (0 : ℤ) ≤ H.wt i t - (Pi.single k 1 : Fin l → ℤ) t
        rw [Pi.single_apply]
        split_ifs with f
        · subst f; omega
        · omega) (by rw [e2, sub_dotProduct, single_dotProduct]; simp only [Pi.one_apply]; omega))
      exact (prod_pow_units u (H.wt s)).isUnit.mul_right_cancel (by rw [← Units.val_mul, ← prod_pow_units_add, ← e1, hb, prod_pow_units_single, ← this, ← mu hs])
  have matrix_left_inverse : ∀ i, 0 ≤ H.wt i → d i = prod_pow_units u (H.wt i) := fun i a => key ((H.wt i ⬝ᵥ 1).toNat + 1) i a (by omega)
  refine mem_torus_iff_diagonal.2 ⟨u, fun k => ⟨ha _, ha _⟩, congrArg _ (funext fun i => (γ.constant_direction_field.base.2 i).elim (matrix_left_inverse i) fun a => ?_)⟩
  exact star_pair_index ((add_comm _ _).trans (ho i)) (matrix_left_inverse _ (by rw [eq_neg_of_add_eq_zero_right (ho i)]; exact neg_nonneg.2 a))

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
