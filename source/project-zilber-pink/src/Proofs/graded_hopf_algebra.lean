import Mathlib
import Proofs.graded_algebra_submonoids
import Proofs.root_weight_diagonal_structure
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus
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

end almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus

namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)

variable {n l : ℕ} {O : Type} [CommRing O]

def matrix_entries_in_ideal (J : Ideal O) (M : sq_matrix n O) : Prop := ∀ i j, M i j ∈ J
def vector_entries_in_ideal (J : Ideal O) (v : vec_2 n O) : Prop := ∀ i, v i ∈ J

section index_pair
variable {J J' : Ideal O} {M N : sq_matrix n O}
theorem divides_add (h : matrix_entries_in_ideal J M) (h' : matrix_entries_in_ideal J N) : matrix_entries_in_ideal J (M + N) := fun i j => by
  rw [Matrix.add_apply]; exact J.add_mem (h i j) (h' i j)
theorem divides_sub (h : matrix_entries_in_ideal J M) (h' : matrix_entries_in_ideal J N) : matrix_entries_in_ideal J (M - N) := fun i j => by
  rw [Matrix.sub_apply]; exact J.sub_mem (h i j) (h' i j)
theorem divides_zero : matrix_entries_in_ideal J (0 : sq_matrix n O) := fun i j => by rw [Matrix.zero_apply]; exact J.zero_mem
theorem divides_mono (left_kernel_of_one_minus_eps : J ≤ J') (h : matrix_entries_in_ideal J M) : matrix_entries_in_ideal J' M := fun i j => left_kernel_of_one_minus_eps (h i j)
theorem divides_mul_pair (h : matrix_entries_in_ideal J M) (h' : matrix_entries_in_ideal J' N) : matrix_entries_in_ideal (J * J') (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
theorem divides_mul_right (h' : matrix_entries_in_ideal J N) : matrix_entries_in_ideal J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h' k j)
theorem divides_mul_left (h : matrix_entries_in_ideal J M) : matrix_entries_in_ideal J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem divides_smul {a : O} (ha : a ∈ J) (M : sq_matrix n O) : matrix_entries_in_ideal J (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact J.mul_mem_right _ ha
theorem divides_list_sum {L : List (sq_matrix n O)} (h : ∀ M ∈ L, matrix_entries_in_ideal J M) : matrix_entries_in_ideal J L.sum := by
  induction L with
  | nil => exact divides_zero
  | cons M L ih =>
    rw [List.sum_cons]
    exact divides_add (h M List.mem_cons_self) (ih fun N hN => h N (List.mem_cons_of_mem _ hN))
theorem mem_vec_mul_of_divides (h : matrix_entries_in_ideal J M) (v : vec_2 n O) : vector_entries_in_ideal J (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem mem_vec_mul_product {v : vec_2 n O} (h : matrix_entries_in_ideal J M) (h' : vector_entries_in_ideal J' v) : vector_entries_in_ideal (J * J') (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k)
end index_pair

section X
variable (H : graded_structure n l)

def single_coord_unit (h2 : O) (i : Fin n) (a : O) : sq_matrix n O :=
  1 + a • ad H.L O (Pi.single i 1) + (h2 * a ^ 2) • ad H.L O (Pi.single i 1) ^ 2
def product_single_coord_units (h2 : O) (L : List (Fin n)) (a : Fin n → O) : sq_matrix n O := (L.map fun i => single_coord_unit H h2 i (a i)).prod

variable {H} {I : Ideal O} {h2 : O}

theorem single_coord_unit_minus_one_in_ideal {a : O} (ha : a ∈ I) (i : Fin n) : matrix_entries_in_ideal I (single_coord_unit H h2 i a - 1) := by
  rw [single_coord_unit, add_assoc, add_sub_cancel_left]
  exact divides_add (divides_smul ha _) (divides_smul (I.mul_mem_left _ (I.pow_mem_of_mem ha 2 two_pos)) _)

theorem product_units_minus_one_in_ideal (L : List (Fin n)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) : matrix_entries_in_ideal I (product_single_coord_units H h2 L a - 1) := by
  induction L with
  | nil => simp only [product_single_coord_units, List.map_nil, List.prod_nil, sub_self]; exact divides_zero
  | cons i L ih =>
    simp only [product_single_coord_units, List.map_cons, List.prod_cons] at ih ⊢
    rw [show single_coord_unit H h2 i (a i) * (L.map fun i => single_coord_unit H h2 i (a i)).prod - 1 =
      (single_coord_unit H h2 i (a i) - 1) * (L.map fun i => single_coord_unit H h2 i (a i)).prod + ((L.map fun i => single_coord_unit H h2 i (a i)).prod - 1) by noncomm_ring]
    exact divides_add (divides_mul_left (single_coord_unit_minus_one_in_ideal (ha i) i)) ih

theorem single_coord_unit_congruence {a b : O} {m : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hab : a - b ∈ I ^ m) (i : Fin n) :
    matrix_entries_in_ideal (I ^ (m + 1)) (single_coord_unit H h2 i a - single_coord_unit H h2 i b - (a - b) • ad H.L O (Pi.single i 1)) := by
  have e : single_coord_unit H h2 i a - single_coord_unit H h2 i b - (a - b) • ad H.L O (Pi.single i 1) =
      (h2 * (a + b) * (a - b)) • ad H.L O (Pi.single i 1) ^ 2 := by
    simp only [single_coord_unit]; module
  rw [e]
  refine divides_smul ?_ _
  rw [pow_succ, mul_comm (h2 * (a + b)) (a - b)]
  exact Ideal.mul_mem_mul hab (I.mul_mem_left _ (I.add_mem ha hb))

theorem ad_bracket_difference_mod_ideal_power (L : List (Fin n)) {a b : Fin n → O} {m : ℕ} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) : matrix_entries_in_ideal (I ^ (m + 1)) (product_single_coord_units H h2 L a - product_single_coord_units H h2 L b -
      (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum) := by
  induction L with
  | nil => simp only [product_single_coord_units, List.map_nil, List.prod_nil, List.sum_nil, sub_self]; exact divides_zero
  | cons i L ih =>
    simp only [product_single_coord_units, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    set P := (L.map fun i => single_coord_unit H h2 i (a i)).prod
    set Q := (L.map fun i => single_coord_unit H h2 i (b i)).prod
    set S := (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum
    set X := single_coord_unit H h2 i (a i)
    set Y := single_coord_unit H h2 i (b i)
    set D := (a i - b i) • ad H.L O (Pi.single i 1)
    have hS : matrix_entries_in_ideal (I ^ m) S := divides_list_sum fun M hM => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      exact divides_smul (hab j) _
    have hPQ : matrix_entries_in_ideal (I ^ m) (P - Q) := by
      rw [show P - Q = (P - Q - S) + S by abel]
      exact divides_add (divides_mono (Ideal.pow_le_pow_right m.le_succ) ih) hS
    rw [show X * P - Y * Q - (D + S) = (X - Y - D) * P + D * (P - 1) + (Y - 1) * (P - Q) + (P - Q - S) by noncomm_ring]
    refine divides_add (divides_add (divides_add (divides_mul_left (single_coord_unit_congruence (ha i) (hb i) (hab i) i)) ?_) ?_) ih
    · rw [smul_mul_assoc, pow_succ]
      intro r s
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (hab i) (divides_mul_right (product_units_minus_one_in_ideal L ha) r s)
    · rw [pow_succ']
      exact divides_mul_pair (single_coord_unit_minus_one_in_ideal (hb i) i) hPQ
end X

section cartan_involution_structure
variable {H : graded_structure n l}

theorem structure_coefficient_vanishes_at_zero_weight {k m i : Fin n} (hk : H.wt k = 0) (hm : m ≠ i) : H.L.c k m i = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (H.torus_is_cartan_subalgebra k i hk)
  have := congrFun hr m
  simp [ad, Pi.single_apply, hm, mulVec, dotProduct] at this
  simpa [eq_comm] using this

theorem ad_bracket_antisymmetry (x y : vec_2 n O) : ad H.L O x *ᵥ y = -(ad H.L O y *ᵥ x) := by
  ext m
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.neg_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [H.L.alt j k m]; push_cast; ring

theorem ad_bracket_matrix_expansion (y : vec_2 n O) (m i : Fin n) : ad H.L O y m i = ∑ k, y k * (H.L.c k m i : O) := by
  simp [ad, Matrix.sum_apply]

theorem ad_single_action_on_weight_vector {y₀ : vec_2 n O} (hy : cartan_involution_structure H y₀) (i : Fin n) :
    ad H.L O y₀ *ᵥ Pi.single i 1 = ad H.L O y₀ i i • Pi.single i 1 := by
  ext m
  rw [mulVec_single_one]
  by_cases hm : m = i
  · subst hm; simp
  · simp only [Pi.smul_apply, Pi.single_apply, hm, if_false, smul_eq_mul, mul_zero, transpose_apply]
    show ad H.L O y₀ m i = 0
    rw [ad_bracket_matrix_expansion]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : H.wt k = 0
    · rw [structure_coefficient_vanishes_at_zero_weight hk hm]; simp
    · rw [hy k hk, zero_mul]

theorem ad_weight_vector_action_on_single {y₀ : vec_2 n O} (hy : cartan_involution_structure H y₀) (i : Fin n) :
    ad H.L O (Pi.single i 1) *ᵥ y₀ = -(ad H.L O y₀ i i • Pi.single i 1) := by
  rw [ad_bracket_antisymmetry, ad_single_action_on_weight_vector hy]
end cartan_involution_structure

section polynomial_data_structure
variable (H : graded_structure n l)
def nonzero_weight_list : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0).toList
def chebvalley_bracket_product (h2 : O) (y : vec_2 n O) (a : Fin n → O) : vec_2 n O := product_single_coord_units H h2 (nonzero_weight_list H) a *ᵥ y
def corrected_coefficient_vector (h2 : O) (y₀ y : vec_2 n O) (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 then a i + Ring.inverse (ad H.L O y₀ i i) * chebvalley_bracket_product H h2 y a i else 0
variable {H}

theorem bracket_sum_distributivity (L : List (Fin n)) (f : Fin n → sq_matrix n O) (v : vec_2 n O) :
    (L.map f).sum *ᵥ v = (L.map fun j => f j *ᵥ v).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp [add_mulVec, ih]

theorem bracket_scalar_pullout (d : O) (M : sq_matrix n O) (v : vec_2 n O) : (d • M) *ᵥ v = d • (M *ᵥ v) := by
  ext m; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem ad_sum_action_on_weight_vector {y₀ : vec_2 n O} (hy : cartan_involution_structure H y₀) (d : Fin n → O) :
    ((nonzero_weight_list H).map fun j => d j • ad H.L O (Pi.single j 1)).sum *ᵥ y₀ = fun i =>
      if H.wt i ≠ 0 then -(d i * ad H.L O y₀ i i) else 0 := by
  rw [bracket_sum_distributivity]
  simp only [bracket_scalar_pullout, ad_weight_vector_action_on_single hy, nonzero_weight_list, Finset.sum_toList]
  ext m
  simp [Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

theorem adic_fixed_point_existence (I : Ideal O) [IsAdicComplete I O] {h2 : O} (h2s : 2 * h2 = 1) (y₀ y : vec_2 n O) (hy0 : cartan_involution_structure H y₀)
    (hu : ∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) (hy : ∀ i, (y - y₀) i ∈ I) :
    ∃ k ∈ H.K (⊤ : Subring O), comparison_condition I k 1 ∧ cartan_involution_structure H (k *ᵥ y) := by
  classical
  have h_g_in_i : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, corrected_coefficient_vector H h2 y₀ y a i ∈ I := by
    intro a ha i
    simp only [corrected_coefficient_vector]
    split_ifs with hi
    · refine I.add_mem (ha i) (I.mul_mem_left _ ?_)
      have e : chebvalley_bracket_product H h2 y a = (product_single_coord_units H h2 (nonzero_weight_list H) a - 1) *ᵥ y + (y - y₀) + y₀ := by
        simp only [chebvalley_bracket_product, sub_mulVec, one_mulVec]; abel
      rw [e, Pi.add_apply, Pi.add_apply, hy0 i hi, add_zero]
      exact I.add_mem (mem_vec_mul_of_divides (product_units_minus_one_in_ideal _ ha) y i) (hy i)
    · exact I.zero_mem
  have h_continuous_on_3 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, corrected_coefficient_vector H h2 y₀ y a i - corrected_coefficient_vector H h2 y₀ y b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [corrected_coefficient_vector]
    split_ifs with hi
    · set S := ((nonzero_weight_list H).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum with h_s_def_3
      have hS : matrix_entries_in_ideal (I ^ m) S := divides_list_sum fun M hM => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
        exact divides_smul (hab j) _
      have e : chebvalley_bracket_product H h2 y a - chebvalley_bracket_product H h2 y b = (product_single_coord_units H h2 (nonzero_weight_list H) a - product_single_coord_units H h2 (nonzero_weight_list H) b - S) *ᵥ y +
          S *ᵥ (y - y₀) + S *ᵥ y₀ := by
        simp only [chebvalley_bracket_product, sub_mulVec, mulVec_sub]; abel
      have e' := congrFun e i
      simp only [Pi.sub_apply, Pi.add_apply] at e'
      have hR : ((product_single_coord_units H h2 (nonzero_weight_list H) a - product_single_coord_units H h2 (nonzero_weight_list H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i ∈ I ^ (m + 1) :=
        Ideal.add_mem _ (mem_vec_mul_of_divides (ad_bracket_difference_mod_ideal_power _ ha hb hab) y i) (by rw [pow_succ]; exact mem_vec_mul_product hS hy i)
      have sy_eq_neg : (S *ᵥ y₀) i = -((a i - b i) * ad H.L O y₀ i i) := by
        rw [h_s_def_3, ad_sum_action_on_weight_vector hy0]; simp [hi]
      have hinv : Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i = 1 := Ring.inverse_mul_cancel _ (hu i hi)
      have : a i + Ring.inverse (ad H.L O y₀ i i) * chebvalley_bracket_product H h2 y a i - (b i + Ring.inverse (ad H.L O y₀ i i) * chebvalley_bracket_product H h2 y b i) =
          Ring.inverse (ad H.L O y₀ i i) * (((product_single_coord_units H h2 (nonzero_weight_list H) a - product_single_coord_units H h2 (nonzero_weight_list H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i) +
          (a i - b i) * (1 - Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i) := by
        have e2 : chebvalley_bracket_product H h2 y a i = chebvalley_bracket_product H h2 y b i + (((product_single_coord_units H h2 (nonzero_weight_list H) a - product_single_coord_units H h2 (nonzero_weight_list H) b - S) *ᵥ y) i +
          (S *ᵥ (y - y₀)) i) + -((a i - b i) * ad H.L O y₀ i i) := by rw [← sy_eq_neg]; linear_combination e'
        rw [e2]; ring
      rw [this, hinv, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hR
    · simp
  let sq : ℕ → Fin n → O := fun k => (corrected_coefficient_vector H h2 y₀ y)^[k] 0
  have sq_recurrence : ∀ k, sq (k + 1) = corrected_coefficient_vector H h2 y₀ y (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have h_sym_in_implies : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [sq_recurrence]; exact h_g_in_i _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [sq_recurrence, zero_add, pow_one]; exact I.sub_mem (h_g_in_i _ (h_sym_in_implies 0) i) (h_sym_in_implies 0 i)
    | succ k ih =>
      intro i
      have := h_continuous_on_3 (k + 1) (sq (k + 1)) (sq k) (h_sym_in_implies _) (h_sym_in_implies _) ih i
      rwa [← sq_recurrence (k + 1), ← sq_recurrence k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have infimum_related_value : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} main_conjunction_third_group_holds => by
      rw [infimum_related_value]; rw [← neg_sub]; exact neg_mem (hc m k main_conjunction_third_group_holds i))
    exact ⟨L, fun k => (infimum_related_value _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have h_l_exists : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (h_sym_in_implies 1 i) this
  have hfix : ∀ i, corrected_coefficient_vector H h2 y₀ y L i = L i := by
    intro i
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := I) _ fun k => (infimum_related_value _ _ _).2 ?_
    rw [sub_zero, show corrected_coefficient_vector H h2 y₀ y L i - L i = (corrected_coefficient_vector H h2 y₀ y L i - corrected_coefficient_vector H h2 y₀ y (sq k) i) + (sq (k + 1) i - L i) by
      rw [sq_recurrence]; ring]
    refine add_mem (Ideal.pow_le_pow_right k.le_succ (h_continuous_on_3 k L (sq k) h_l_exists (h_sym_in_implies k) (fun j => ?_) i))
      (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
    rw [← neg_sub]; exact neg_mem (hL j k)
  refine ⟨product_single_coord_units H h2 (nonzero_weight_list H) L, ?_, fun i j => product_units_minus_one_in_ideal _ h_l_exists i j, fun i hi => ?_⟩
  · refine Submonoid.list_prod_mem _ fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' : H.wt j ≠ 0 := by simpa [nonzero_weight_list] using hj
    exact Submonoid.subset_closure (Or.inr ⟨j, hj', L j, trivial, h2, h2s, rfl⟩)
  · have h := hfix i
    simp only [corrected_coefficient_vector, hi, ne_eq, not_false_eq_true, if_true, add_eq_left] at h
    have h' := congrArg (ad H.L O y₀ i i * ·) h
    simp only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hu i hi), one_mul] at h'
    exact h'
end polynomial_data_structure

section h_section_44
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus
variable {H : graded_structure n l}

theorem hensel_lemma_adic_algebraic_group_decomposition (I : Ideal O) [IsAdicComplete I O] (Φ : (Fin n → O) → Fin n → O)
    (h_g_in_i : ∀ a, (∀ i, a i ∈ I) → ∀ i, Φ a i ∈ I)
    (h_continuous_on_3 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, Φ a i - Φ b i ∈ I ^ (m + 1)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ Φ L = L := by
  let sq : ℕ → Fin n → O := fun k => Φ^[k] 0
  have sq_recurrence : ∀ k, sq (k + 1) = Φ (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have h_sym_in_implies : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [sq_recurrence]; exact h_g_in_i _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [sq_recurrence, zero_add, pow_one]; exact I.sub_mem (h_g_in_i _ (h_sym_in_implies 0) i) (h_sym_in_implies 0 i)
    | succ k ih =>
      intro i
      have := h_continuous_on_3 (k + 1) (sq (k + 1)) (sq k) (h_sym_in_implies _) (h_sym_in_implies _) ih i
      rwa [← sq_recurrence (k + 1), ← sq_recurrence k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have infimum_related_value : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} main_conjunction_third_group_holds => by
      rw [infimum_related_value]; rw [← neg_sub]; exact neg_mem (hc m k main_conjunction_third_group_holds i))
    exact ⟨L, fun k => (infimum_related_value _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have h_l_exists : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (h_sym_in_implies 1 i) this
  refine ⟨L, h_l_exists, funext fun i => ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun k => (infimum_related_value _ _ _).2 ?_
  rw [sub_zero, show Φ L i - L i = (Φ L i - Φ (sq k) i) + (sq (k + 1) i - L i) by rw [sq_recurrence]; ring]
  refine add_mem (Ideal.pow_le_pow_right k.le_succ (h_continuous_on_3 k L (sq k) h_l_exists (h_sym_in_implies k) (fun j => ?_) i))
    (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
  rw [← neg_sub]; exact neg_mem (hL j k)

theorem chevalley_element_inverse_product (γ : hypothesis_structure_nonzero_weights H O) (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0) (a : Fin n → O) :
    product_single_coord_units H (Ring.inverse 2) L a * product_single_coord_units H (Ring.inverse 2) L.reverse (-a) = 1 := by
  induction L with
  | nil => simp [product_single_coord_units]
  | cons i L ih =>
    have hx : single_coord_unit H (Ring.inverse 2) i (a i) * single_coord_unit H (Ring.inverse 2) i ((-a) i) = 1 :=
      x_mul_neg_x_eq_one γ (hL i List.mem_cons_self) (a i)
    have ih' := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    simp only [product_single_coord_units, List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at ih' ⊢
    rw [mul_assoc, ← mul_assoc (List.prod _), ih', one_mul, hx]

theorem chevalley_element_in_group {Λ : lie_algebra_basis_structure l} (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0 ∧ H.wt i ∈ Λ) (a : Fin n → O) :
    product_single_coord_units H (Ring.inverse 2) L a ∈ G H Λ (⊤ : Subring O) := by
  refine Submonoid.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact root_elem_in_group_G (hL j hj).1 (hL j hj).2 (Subring.mem_top _)

theorem pairing_bilinear_form_vanishes_when_weight_sum_nonzero {j k : Fin n} (h : H.wt j + H.wt k ≠ 0) : almost_complex_lattice_automorphic.transpose_relation H.L O j k = 0 := by
  have : (H.L.c j * H.L.c k).trace = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra kernel_nonzero
    have h1 := H.to_onnf_abbrev j b a (left_ne_zero_of_mul kernel_nonzero)
    have h2 := H.to_onnf_abbrev k a b (right_ne_zero_of_mul kernel_nonzero)
    exact h (funext fun t => by
      have e1 := congrFun h1 t
      have e2 := congrFun h2 t
      simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
      omega)
  simp [almost_complex_lattice_automorphic.transpose_relation, this]

theorem trace_of_commutator_product_equals_pairing (j k : Fin n) : (ad H.L O (Pi.single j 1) * ad H.L O (Pi.single k 1)).trace = almost_complex_lattice_automorphic.transpose_relation H.L O j k := by
  rw [← ad_trace_bilinear_form, single_one_dotProduct, mulVec_single_one]; rfl

theorem trace_diagonal_times_ad_vanishes {k : Fin n} (hk : H.wt k ≠ 0) (v : Fin n → O) : (diagonal v * ad H.L O (Pi.single k 1)).trace = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, ad_single_basis_image, Matrix.map_apply]
  by_cases h : H.L.c k a a = 0
  · rw [h, Int.cast_zero, mul_zero]
  · exact absurd (by have := congrFun (H.to_onnf_abbrev k a a h); funext t; have := congrFun (H.to_onnf_abbrev k a a h) t; simp only [Pi.add_apply] at this; simp only [Pi.zero_apply]; omega) hk

theorem ideal_membership_preserved_under_matrix_action {J : Ideal O} {v : vec_2 n O} (h : vector_entries_in_ideal J v) (A : sq_matrix n O) : vector_entries_in_ideal J (A *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h k)

theorem ad_map_preserves_ideal_membership {J : Ideal O} {v : vec_2 n O} (h : vector_entries_in_ideal J v) : matrix_entries_in_ideal J (ad H.L O v) := fun i j => by
  rw [ad_bracket_matrix_expansion]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h k)

theorem trace_in_ideal_from_ideal_matrix {J : Ideal O} {M : sq_matrix n O} (h : matrix_entries_in_ideal J M) : M.trace ∈ J :=
  Ideal.sum_mem _ fun a _ => h a a

theorem existence_of_correction_vector (γ : hypothesis_structure_nonzero_weights H O) {J J' : Ideal O} {Y : sq_matrix n O} (hY : matrix_entries_in_ideal J Y)
    (hd : ∀ j, matrix_entries_in_ideal J' (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y))) :
    ∃ w : vec_2 n O, vector_entries_in_ideal J w ∧ matrix_entries_in_ideal J' (Y - ad H.L O w) := by
  have differentiability_of_matrix_determinant : IsUnit (almost_complex_lattice_automorphic.transpose_relation H.L O).det := γ.transpose_relation
  set v : vec_2 n O := fun j => (ad H.L O (Pi.single j 1) * Y).trace
  set y := (almost_complex_lattice_automorphic.transpose_relation H.L O)⁻¹ *ᵥ v
  have hy : almost_complex_lattice_automorphic.transpose_relation H.L O *ᵥ y = v := by rw [mulVec_mulVec, mul_nonsing_inv _ differentiability_of_matrix_determinant, one_mulVec]
  have h_vec_mul_zero : vector_entries_in_ideal J v := fun j => trace_in_ideal_from_ideal_matrix (divides_mul_right hY)
  refine ⟨y, ideal_membership_preserved_under_matrix_action h_vec_mul_zero _, ?_⟩
  have h1 : ∀ w, (ad H.L O w * (Y - ad H.L O y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← ad_trace_bilinear_form, hy, ad_linear_expansion, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  set D := Y - ad H.L O y
  intro a i
  have hcol : vector_entries_in_ideal J' (almost_complex_lattice_automorphic.transpose_relation H.L O *ᵥ (D *ᵥ Pi.single i 1)) := fun j => by
    have key : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D)).trace = 0 := by
      have := h1 (ad H.L O (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [ad_antisymmetry_lie_algebra_adjoint_properties] at this
      have e1 : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1))).trace =
          (ad H.L O (Pi.single i 1) * ad H.L O (Pi.single j 1) * D).trace := by
        rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
      rw [mul_sub, trace_sub, e1, ← mul_assoc, ← trace_sub, ← sub_mul]
      exact this
    have e2 : ad H.L O (D *ᵥ Pi.single i 1) = (ad H.L O (Y *ᵥ Pi.single i 1) - (Y * ad H.L O (Pi.single i 1) -
        ad H.L O (Pi.single i 1) * Y)) + (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D) := by
      simp only [D, sub_mulVec, ad_subtractive_simultaneous_diagonalization_lie, ad_antisymmetry_lie_algebra_adjoint_properties]; noncomm_ring
    rw [← single_one_dotProduct j (_ *ᵥ _), ad_trace_bilinear_form, e2, mul_add, trace_add, key, add_zero]
    exact trace_in_ideal_from_ideal_matrix (divides_mul_right (hd i))
  have : D *ᵥ Pi.single i 1 = (almost_complex_lattice_automorphic.transpose_relation H.L O)⁻¹ *ᵥ (almost_complex_lattice_automorphic.transpose_relation H.L O *ᵥ (D *ᵥ Pi.single i 1)) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ differentiability_of_matrix_determinant, one_mulVec]
  have h2 := ideal_membership_preserved_under_matrix_action hcol (almost_complex_lattice_automorphic.transpose_relation H.L O)⁻¹ a
  rw [← this, mulVec_single_one] at h2
  exact h2
end h_section_44

section section_start_19
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus
variable (H : graded_structure n l) (Λ : lie_algebra_basis_structure l)

open Classical in
def filtered_weight_indices : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0 ∧ H.wt i ∈ Λ).toList

theorem mem_filtered_weight_indices_iff (i : Fin n) : i ∈ filtered_weight_indices H Λ ↔ H.wt i ≠ 0 ∧ H.wt i ∈ Λ := by
  classical
  simp [filtered_weight_indices]

variable (u₀ : Fin l → Oˣ) (g : sq_matrix n O) (op : Fin n → Fin n)
def conjugation_by_weighted_exponential (a : Fin n → O) : sq_matrix n O :=
  product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ) a * g * product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ).reverse (-a)
def coefficient_extraction_algebraic_group_decomposition (M : sq_matrix n O) (i : Fin n) : O :=
  Ring.inverse (almost_complex_lattice_automorphic.transpose_relation H.L O i (op i)) * ((diagonal_torus_element_root_group_frobenius H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace
open Classical in
def adjusted_vector_algebraic_group_decomposition (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 ∧ H.wt i ∈ Λ then
    a i - Ring.inverse (((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * coefficient_extraction_algebraic_group_decomposition H u₀ op (conjugation_by_weighted_exponential H Λ g a) i else 0

variable {H Λ u₀ g op} {I : Ideal O}

theorem negation_distributes_over_ad_sum (L : List (Fin n)) (a b : Fin n → O) :
    (L.map fun j => ((-a) j - (-b) j) • ad H.L O (Pi.single j 1)).sum = -(L.map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.neg_apply, neg_add]
    congr 1
    rw [← neg_smul]; congr 1; ring

theorem inverse_unit_product_is_one (u : Fin l → Oˣ) : diagonal_torus_element_root_group_frobenius H u⁻¹ * diagonal_torus_element_root_group_frobenius H u = 1 := by
  rw [diagonal_mul_2, inv_mul_cancel, diagonal_one_root_group_frobenius]

theorem conjugation_preserves_ideal_congruence (hg : matrix_entries_in_ideal I (g - diagonal_torus_element_root_group_frobenius H u₀)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) :
    matrix_entries_in_ideal I (conjugation_by_weighted_exponential H Λ g a - diagonal_torus_element_root_group_frobenius H u₀) := by
  set k := product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ) a
  set k' := product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ).reverse (-a)
  have h1 : matrix_entries_in_ideal I (k - 1) := product_units_minus_one_in_ideal _ ha
  have h2 : matrix_entries_in_ideal I (k' - 1) := product_units_minus_one_in_ideal _ fun i => neg_mem (ha i)
  rw [conjugation_by_weighted_exponential, show k * g * k' - diagonal_torus_element_root_group_frobenius H u₀ = (k - 1) * g * k' + (g - diagonal_torus_element_root_group_frobenius H u₀) * k' + diagonal_torus_element_root_group_frobenius H u₀ * (k' - 1) by noncomm_ring]
  exact divides_add (divides_add (divides_mul_left (divides_mul_left h1)) (divides_mul_left hg)) (divides_mul_right h2)

theorem difference_of_conjugations_mod_higher_power (hg : matrix_entries_in_ideal I (g - diagonal_torus_element_root_group_frobenius H u₀)) {m : ℕ} {a b : Fin n → O} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) :
    matrix_entries_in_ideal (I ^ (m + 1)) (conjugation_by_weighted_exponential H Λ g a - conjugation_by_weighted_exponential H Λ g b - (((filtered_weight_indices H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * diagonal_torus_element_root_group_frobenius H u₀ -
      diagonal_torus_element_root_group_frobenius H u₀ * ((filtered_weight_indices H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum)) := by
  set S := ((filtered_weight_indices H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum
  set preserves_mem := product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ) a
  set bound_composed := product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ) b
  set ka' := product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ).reverse (-a)
  set kb' := product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ).reverse (-b)
  set t₀ := diagonal_torus_element_root_group_frobenius H u₀
  have hS : matrix_entries_in_ideal (I ^ m) S := divides_list_sum fun M hM => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    exact divides_smul (hab j) _
  have d1 : matrix_entries_in_ideal (I ^ (m + 1)) (preserves_mem - bound_composed - S) := ad_bracket_difference_mod_ideal_power _ ha hb hab
  have d2 : matrix_entries_in_ideal (I ^ (m + 1)) (ka' - kb' - -S) := by
    have := ad_bracket_difference_mod_ideal_power (h2 := Ring.inverse 2) (H := H) (filtered_weight_indices H Λ).reverse (a := -a) (b := -b) (fun i => neg_mem (ha i))
      (fun i => neg_mem (hb i)) (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]; rw [← neg_sub]; exact neg_mem (hab i))
    rwa [negation_distributes_over_ad_sum, List.map_reverse, List.sum_reverse] at this
  have hD : matrix_entries_in_ideal (I ^ m) (ka' - kb') := by
    rw [show ka' - kb' = (ka' - kb' - -S) + -S by abel]
    exact divides_add (divides_mono (Ideal.pow_le_pow_right m.le_succ) d2) (by
      rw [← zero_sub]; exact divides_sub divides_zero hS)
  have a_prime_plus_two_le_k : matrix_entries_in_ideal I (ka' - 1) := product_units_minus_one_in_ideal _ fun i => neg_mem (ha i)
  have diophantine_approximation_property_holds_integral_extension_automorphism : matrix_entries_in_ideal I (bound_composed - 1) := product_units_minus_one_in_ideal _ hb
  rw [conjugation_by_weighted_exponential, conjugation_by_weighted_exponential]
  rw [show preserves_mem * g * ka' - bound_composed * g * kb' - (S * t₀ - t₀ * S) = (preserves_mem - bound_composed - S) * g * ka' + S * (g - t₀) * ka' +
      S * t₀ * (ka' - 1) + (bound_composed - 1) * g * (ka' - kb') + (g - t₀) * (ka' - kb') + t₀ * (ka' - kb' - -S) by noncomm_ring]
  refine divides_add (divides_add (divides_add (divides_add (divides_add ?_ ?_) ?_) ?_) ?_) (divides_mul_right d2)
  · exact divides_mul_left (divides_mul_left d1)
  · rw [pow_succ]; exact divides_mul_left (divides_mul_pair hS hg)
  · rw [pow_succ]; exact divides_mul_pair (divides_mul_left hS) a_prime_plus_two_le_k
  · rw [pow_succ']; exact divides_mul_pair (divides_mul_left diophantine_approximation_property_holds_integral_extension_automorphism) hD
  · rw [pow_succ']; exact divides_mul_pair hg hD

theorem weight_zero_index_uniqueness {i j : Fin n} (hi : H.wt i ≠ 0) (h : H.wt j + H.wt (op i) = 0) (base_result_concludes_main_package : H.wt i + H.wt (op i) = 0) : j = i :=
  H.one j i (by rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left base_result_concludes_main_package]) (by
    rw [eq_neg_of_add_eq_zero_left h, ← eq_neg_of_add_eq_zero_left base_result_concludes_main_package]; exact hi)

theorem trace_commutator_diagonal_entry (base_result_concludes_main_package : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n}
    (d : Fin n → O) (ik_le_jk_plus_lk : i ∈ filtered_weight_indices H Λ) :
    ((diagonal_torus_element_root_group_frobenius H u₀⁻¹ * (((filtered_weight_indices H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum * diagonal_torus_element_root_group_frobenius H u₀ -
      diagonal_torus_element_root_group_frobenius H u₀ * ((filtered_weight_indices H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum)) * ad H.L O (Pi.single (op i) 1)).trace =
      d i * ((((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * almost_complex_lattice_automorphic.transpose_relation H.L O i (op i)) := by
  classical
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : H.wt i ≠ 0 := ((mem_filtered_weight_indices_iff H Λ i).1 ik_le_jk_plus_lk).1
  have e1 : ∀ j, diagonal_torus_element_root_group_frobenius H u₀⁻¹ * (ad H.L O (Pi.single j 1) * diagonal_torus_element_root_group_frobenius H u₀) = ((prod_pow_units u₀⁻¹ (H.wt j) : Oˣ) : O) • ad H.L O (Pi.single j 1) := by
    intro j
    rw [← mul_assoc, diagonal_commutes_with_root_vec, smul_mul_assoc, mul_assoc, inverse_unit_product_is_one, mul_one]
  have e2 : ∀ j, ((diagonal_torus_element_root_group_frobenius H u₀⁻¹ * (ad H.L O (Pi.single j 1) * diagonal_torus_element_root_group_frobenius H u₀ - diagonal_torus_element_root_group_frobenius H u₀ * ad H.L O (Pi.single j 1))) *
      ad H.L O (Pi.single (op i) 1)).trace = (((prod_pow_units u₀⁻¹ (H.wt j) : Oˣ) : O) - 1) * almost_complex_lattice_automorphic.transpose_relation H.L O j (op i) := by
    intro j
    rw [mul_sub, e1, ← mul_assoc, inverse_unit_product_is_one, one_mul, sub_mul, trace_sub, smul_mul_assoc, trace_smul, trace_of_commutator_product_equals_pairing,
      smul_eq_mul]
    ring
  simp only [filtered_weight_indices, Finset.sum_map_toList]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, trace_sum]
  rw [Finset.sum_eq_single i]
  · rw [show d i • ad H.L O (Pi.single i 1) * diagonal_torus_element_root_group_frobenius H u₀ - diagonal_torus_element_root_group_frobenius H u₀ * (d i • ad H.L O (Pi.single i 1)) =
      d i • (ad H.L O (Pi.single i 1) * diagonal_torus_element_root_group_frobenius H u₀ - diagonal_torus_element_root_group_frobenius H u₀ * ad H.L O (Pi.single i 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul]
  · intro j _ hj
    rw [show d j • ad H.L O (Pi.single j 1) * diagonal_torus_element_root_group_frobenius H u₀ - diagonal_torus_element_root_group_frobenius H u₀ * (d j • ad H.L O (Pi.single j 1)) =
      d j • (ad H.L O (Pi.single j 1) * diagonal_torus_element_root_group_frobenius H u₀ - diagonal_torus_element_root_group_frobenius H u₀ * ad H.L O (Pi.single j 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul,
      pairing_bilinear_form_vanishes_when_weight_sum_nonzero (fun h => hj (weight_zero_index_uniqueness kernel_preservation_bounded_height_polynomials_and_eigenform_existence h (base_result_concludes_main_package i))), mul_zero, mul_zero]
  · intro h; exact absurd (by simpa using (mem_filtered_weight_indices_iff H Λ i).1 ik_le_jk_plus_lk) h
end section_start_19

section section_name_47
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus
variable {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {u₀ : Fin l → Oˣ} {g : sq_matrix n O} {op : Fin n → Fin n} {I : Ideal O}

theorem adic_approximation_trace_vanishing [IsAdicComplete I O] (base_result_concludes_main_package : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (almost_complex_lattice_automorphic.transpose_relation H.L O i (op i)))
    (hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O) - 1))
    (hg : matrix_entries_in_ideal I (g - diagonal_torus_element_root_group_frobenius H u₀)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ ∀ i ∈ filtered_weight_indices H Λ,
      ((diagonal_torus_element_root_group_frobenius H u₀⁻¹ * conjugation_by_weighted_exponential H Λ g L - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0 := by
  classical
  have hz : ∀ M : sq_matrix n O, diagonal_torus_element_root_group_frobenius H u₀⁻¹ * M - 1 = diagonal_torus_element_root_group_frobenius H u₀⁻¹ * (M - diagonal_torus_element_root_group_frobenius H u₀) := fun M => by rw [mul_sub, inverse_unit_product_is_one]
  have h_g_in_i : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, adjusted_vector_algebraic_group_decomposition H Λ u₀ g op a i ∈ I := by
    intro a ha i
    simp only [adjusted_vector_algebraic_group_decomposition]
    split_ifs with hi
    · refine I.sub_mem (ha i) (I.mul_mem_left _ (I.mul_mem_left _ ?_))
      rw [hz]
      exact trace_in_ideal_from_ideal_matrix (divides_mul_left (divides_mul_right (conjugation_preserves_ideal_congruence hg ha)))
    · exact I.zero_mem
  have h_continuous_on_3 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, adjusted_vector_algebraic_group_decomposition H Λ u₀ g op a i - adjusted_vector_algebraic_group_decomposition H Λ u₀ g op b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [adjusted_vector_algebraic_group_decomposition]
    split_ifs with hi
    · have hR := difference_of_conjugations_mod_higher_power (Λ := Λ) hg ha hb hab
      have h_linear_map := trace_commutator_diagonal_entry (Λ := Λ) (u₀ := u₀) base_result_concludes_main_package (fun j => a j - b j) ((mem_filtered_weight_indices_iff H Λ i).2 hi)
      beta_reduce at h_linear_map
      have hr := trace_in_ideal_from_ideal_matrix (divides_mul_left (N := ad H.L O (Pi.single (op i) 1)) (divides_mul_right (M := diagonal_torus_element_root_group_frobenius H u₀⁻¹) hR))
      set χ := ((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O)
      set κ := almost_complex_lattice_automorphic.transpose_relation H.L O i (op i)
      have key : coefficient_extraction_algebraic_group_decomposition H u₀ op (conjugation_by_weighted_exponential H Λ g a) i - coefficient_extraction_algebraic_group_decomposition H u₀ op (conjugation_by_weighted_exponential H Λ g b) i = Ring.inverse κ *
          (((diagonal_torus_element_root_group_frobenius H u₀⁻¹ * (conjugation_by_weighted_exponential H Λ g a - conjugation_by_weighted_exponential H Λ g b - (((filtered_weight_indices H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * diagonal_torus_element_root_group_frobenius H u₀ -
            diagonal_torus_element_root_group_frobenius H u₀ * ((filtered_weight_indices H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
            (a i - b i) * ((χ - 1) * κ)) := by
        rw [← h_linear_map]
        simp only [coefficient_extraction_algebraic_group_decomposition, mul_sub, sub_mul, trace_sub]
        ring
      have e : a i - Ring.inverse (χ - 1) * coefficient_extraction_algebraic_group_decomposition H u₀ op (conjugation_by_weighted_exponential H Λ g a) i -
          (b i - Ring.inverse (χ - 1) * coefficient_extraction_algebraic_group_decomposition H u₀ op (conjugation_by_weighted_exponential H Λ g b) i) =
          -(Ring.inverse (χ - 1) * Ring.inverse κ) * ((diagonal_torus_element_root_group_frobenius H u₀⁻¹ * (conjugation_by_weighted_exponential H Λ g a - conjugation_by_weighted_exponential H Λ g b -
            (((filtered_weight_indices H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * diagonal_torus_element_root_group_frobenius H u₀ -
            diagonal_torus_element_root_group_frobenius H u₀ * ((filtered_weight_indices H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
          (a i - b i) * (1 - (Ring.inverse (χ - 1) * (χ - 1)) * (Ring.inverse κ * κ)) := by
        linear_combination (-Ring.inverse (χ - 1)) * key
      rw [e, Ring.inverse_mul_cancel _ (hχ i hi.1 hi.2), Ring.inverse_mul_cancel _ (hκ i hi.1), mul_one, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hr
    · simp
  obtain ⟨L, hL, hfix⟩ := hensel_lemma_adic_algebraic_group_decomposition I (adjusted_vector_algebraic_group_decomposition H Λ u₀ g op) h_g_in_i h_continuous_on_3
  refine ⟨L, hL, fun i hi => ?_⟩
  have hi' := (mem_filtered_weight_indices_iff H Λ i).1 hi
  have h0 := congrFun hfix i
  simp only [adjusted_vector_algebraic_group_decomposition, hi', ne_eq, not_false_eq_true, and_self, if_true, sub_eq_self] at h0
  have h1 : coefficient_extraction_algebraic_group_decomposition H u₀ op (conjugation_by_weighted_exponential H Λ g L) i = 0 := by
    have := congrArg ((((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * ·) h0
    simpa only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hχ i hi'.1 hi'.2), one_mul] using this
  have h2 := congrArg (almost_complex_lattice_automorphic.transpose_relation H.L O i (op i) * ·) h1
  simpa only [coefficient_extraction_algebraic_group_decomposition, mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi'.1), one_mul] using h2
end section_name_47

section h_section_58
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus
variable {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {I : Ideal O}

theorem zero_weight_diagonal_integer_span (σ : Std H) : ∃ poly_size_bound : Fin n → Fin l → ℤ, ∀ j, H.wt j = 0 → ∀ a, H.L.c j a a = H.wt a ⬝ᵥ poly_size_bound j := by
  choose b hb using σ.base.1
  refine ⟨fun j k => H.L.c j (b k) (b k), fun j hj a => ?_⟩
  obtain ⟨t, ht⟩ := σ.linear_combination_of_evaluations (y := (Pi.single j 1 : vec_2 n ℝ)) (fun i hi => by
    rw [Pi.single_apply, if_neg (fun e : i = j => hi (by rw [e]; exact hj))])
  have hd : ∀ a, ((H.L.c j a a : ℤ) : ℝ) = ∑ k, (H.wt a k : ℝ) * t k := fun a => by
    have := congrFun (congrFun ht a) a
    rw [ad_single_basis_image, Matrix.map_apply] at this
    rw [this]; simp [digit_weighted_with_piecewise_gamma, dotProduct]
  have main_approximation_existence_e7_padic_matrix_and_dense_action : ∀ k, t k = ((H.L.c j (b k) (b k) : ℤ) : ℝ) := fun k => by
    rw [hd, hb]; simp [Pi.single_apply]
  apply Int.cast_injective (α := ℝ)
  rw [hd]; simp [dotProduct, main_approximation_existence_e7_padic_matrix_and_dense_action]

theorem unit_power_mod_ideal_sq {J : Ideal O} {τ : O} (hτ : τ ∈ J) (v : Oˣ) (boolean_component_weight : (v : O) = 1 + τ) (z : ℤ) :
    ((v ^ z : Oˣ) : O) - (1 + (z : O) * τ) ∈ J * J := by
  have hB : ((v⁻¹ : Oˣ) : O) * (1 + τ) = 1 := by rw [← boolean_component_weight, Units.inv_mul]
  have etale_lifting_3 : ((v⁻¹ : Oˣ) : O) - (1 - τ) = ((v⁻¹ : Oˣ) : O) * (τ * τ) := by linear_combination (1 - τ) * hB
  have tau_in_coset : τ * τ ∈ J * J := Ideal.mul_mem_mul hτ hτ
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, boolean_component_weight]
    convert_to (((v ^ (k : ℤ) : Oˣ) : O) - (1 + ((k : ℤ) : O) * τ)) * (1 + τ) + ((k : ℤ) : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    exact add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ tau_in_coset)
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul]
    convert_to (((v ^ (-(k : ℤ)) : Oˣ) : O) - (1 + ((-(k : ℤ) : ℤ) : O) * τ)) * ((v⁻¹ : Oˣ) : O) +
      (1 - (k : O) * τ) * (((v⁻¹ : Oˣ) : O) - (1 - τ)) + (k : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    rw [etale_lifting_3]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ tau_in_coset)))
      (Ideal.mul_mem_left _ _ tau_in_coset)

theorem product_units_mod_ideal_sq {J : Ideal O} {τ : Fin l → O} (hτ : ∀ k, τ k ∈ J) (v : Fin l → Oˣ) (boolean_component_weight : ∀ k, (v k : O) = 1 + τ k)
    (z : Fin l → ℤ) : ((prod_pow_units v z : Oˣ) : O) - (1 + ∑ k, (z k : O) * τ k) ∈ J * J := by
  classical
  have : ∀ s : Finset (Fin l), ((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k) ∈ J * J := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Units.val_mul]
      have hb : ∑ k ∈ s, (z k : O) * τ k ∈ J := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hτ k)
      convert_to (((v k ^ z k : Oˣ) : O) - (1 + (z k : O) * τ k)) * ((∏ k ∈ s, v k ^ z k : Oˣ) : O) +
        (1 + (z k : O) * τ k) * (((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k)) +
        ((z k : O) * τ k) * (∑ k ∈ s, (z k : O) * τ k) ∈ J * J using 1
      · ring
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ (unit_power_mod_ideal_sq (hτ k) (v k) (boolean_component_weight k) (z k))) (Ideal.mul_mem_left _ _ ih))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hτ k)) hb)
  exact this Finset.univ

theorem diagonal_matrix_minus_one (v : Fin l → Oˣ) : diagonal_torus_element_root_group_frobenius H v - 1 = diagonal fun a => ((prod_pow_units v (H.wt a) : Oˣ) : O) - 1 := by
  rw [diagonal_torus_element_root_group_frobenius, ← diagonal_one, diagonal_sub]

theorem trace_ad_product_weight_entry {op : Fin n → Fin n} (base_result_concludes_main_package : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n} (hi : H.wt i ≠ 0) (w : vec_2 n O) :
    (ad H.L O w * ad H.L O (Pi.single (op i) 1)).trace = w i * almost_complex_lattice_automorphic.transpose_relation H.L O i (op i) := by
  classical
  rw [ad_linear_expansion, Finset.sum_mul, trace_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, trace_smul, trace_of_commutator_product_equals_pairing, smul_eq_mul]
  · intro j _ hj
    rw [smul_mul_assoc, trace_smul, trace_of_commutator_product_equals_pairing, pairing_bilinear_form_vanishes_when_weight_sum_nonzero (fun h => hj (weight_zero_index_uniqueness hi h (base_result_concludes_main_package i))), smul_zero]
  · simp

theorem adic_inductive_lift_step [IsAdicComplete I O] (γ : graded_hopf_algebra_structure H O) {op : Fin n → Fin n} (base_result_concludes_main_package : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (almost_complex_lattice_automorphic.transpose_relation H.L O i (op i))) {u₀ : Fin l → Oˣ} {M : sq_matrix n O}
    (hM : M ∈ G H Λ (⊤ : Subring O))
    (pred_trace : ∀ i ∈ filtered_weight_indices H Λ, ((diagonal_torus_element_root_group_frobenius H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0)
    {m : ℕ} {u₁ : Fin l → Oˣ} (h1 : matrix_entries_in_ideal I (diagonal_torus_element_root_group_frobenius H u₁ - diagonal_torus_element_root_group_frobenius H u₀)) (h2 : matrix_entries_in_ideal (I ^ (m + 1)) (M - diagonal_torus_element_root_group_frobenius H u₁)) :
    ∃ sum_problem_instance_parameters : Fin l → Oˣ, matrix_entries_in_ideal I (diagonal_torus_element_root_group_frobenius H sum_problem_instance_parameters - diagonal_torus_element_root_group_frobenius H u₀) ∧ matrix_entries_in_ideal (I ^ (m + 1 + 1)) (M - diagonal_torus_element_root_group_frobenius H sum_problem_instance_parameters) := by
  classical
  set J := I ^ (m + 1) with left_kernel_of_one_minus_eps
  have hJI : J ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero m)
  have h_period_domain_exists : J * J ≤ I ^ (m + 1 + 1) := by rw [left_kernel_of_one_minus_eps, ← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  set N := diagonal_torus_element_root_group_frobenius H u₁⁻¹ * M with hN
  set Y := N - 1 with h_y_def_4
  have hMN : M = diagonal_torus_element_root_group_frobenius H u₁ * N := by rw [hN, ← mul_assoc, diagonal_inv, one_mul]
  have h_card_bijection : N = 1 + Y := by rw [h_y_def_4]; abel
  have three_n_le_gn : N ∈ G H Λ (⊤ : Subring O) := mul_mem (torus_in_group_G (diagonal_in_full_torus _)) hM
  have hY : matrix_entries_in_ideal J Y := by
    rw [show Y = diagonal_torus_element_root_group_frobenius H u₁⁻¹ * (M - diagonal_torus_element_root_group_frobenius H u₁) by rw [h_y_def_4, hN, mul_sub, inverse_unit_product_is_one]]
    exact divides_mul_right h2
  have h_log_height_bound_5 : parabolic_automorphism_structure H.L N := group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights three_n_le_gn
  have hd : ∀ j, matrix_entries_in_ideal (J * J) (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y)) := by
    intro j
    have hN1 := h_log_height_bound_5 (Pi.single j 1)
    rw [h_card_bijection, add_mulVec, one_mulVec, ad_additive_adjoint_structure_constants] at hN1
    rw [show ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y) =
      -((1 + Y) * ad H.L O (Pi.single j 1) - (ad H.L O (Pi.single j 1) + ad H.L O (Y *ᵥ Pi.single j 1)) * (1 + Y)) -
        ad H.L O (Y *ᵥ Pi.single j 1) * Y by noncomm_ring, hN1, sub_self, neg_zero, zero_sub, ← zero_sub]
    exact divides_sub divides_zero (divides_mul_pair (ad_map_preserves_ideal_membership (mem_vec_mul_of_divides hY _)) hY)
  obtain ⟨w, hw, h_chain_a_bound⟩ := existence_of_correction_vector γ.tohypothesis_structure_nonzero_weights hY hd
  have h_entries_in_ideal : matrix_entries_in_ideal (I ^ (m + 1 + 1)) (Y - ad H.L O w) := divides_mono h_period_domain_exists h_chain_a_bound
  have moller_column_decomposition : matrix_entries_in_ideal I (diagonal_torus_element_root_group_frobenius H (u₀⁻¹ * u₁) - 1) := by
    rw [show diagonal_torus_element_root_group_frobenius H (u₀⁻¹ * u₁) - 1 = diagonal_torus_element_root_group_frobenius H u₀⁻¹ * (diagonal_torus_element_root_group_frobenius H u₁ - diagonal_torus_element_root_group_frobenius H u₀) by rw [mul_sub, inverse_unit_product_is_one, diagonal_mul_2]]
    exact divides_mul_right h1
  have hwr : ∀ i, H.wt i ≠ 0 → w i ∈ I ^ (m + 1 + 1) := by
    intro i hi
    have h_op_nonneg : H.wt (op i) ≠ 0 := fun e => hi (by simpa [e] using base_result_concludes_main_package i)
    by_cases hΛ : H.wt i ∈ Λ
    · have h0 := pred_trace i ((mem_filtered_weight_indices_iff H Λ i).2 ⟨hi, hΛ⟩)
      set E := ad H.L O (Pi.single (op i) 1)
      have e1 : diagonal_torus_element_root_group_frobenius H u₀⁻¹ * M - 1 = (diagonal_torus_element_root_group_frobenius H (u₀⁻¹ * u₁) - 1) + (diagonal_torus_element_root_group_frobenius H (u₀⁻¹ * u₁) - 1) * Y + (Y - ad H.L O w) + ad H.L O w := by
        rw [hMN, h_card_bijection, ← diagonal_mul_2]; noncomm_ring
      rw [e1, add_mul, add_mul, add_mul, trace_add, trace_add, trace_add, trace_ad_product_weight_entry base_result_concludes_main_package hi] at h0
      rw [diagonal_matrix_minus_one (H := H) (u₀⁻¹ * u₁), trace_diagonal_times_ad_vanishes h_op_nonneg, zero_add] at h0
      rw [← diagonal_matrix_minus_one (H := H) (u₀⁻¹ * u₁)] at h0
      have hx : w i * almost_complex_lattice_automorphic.transpose_relation H.L O i (op i) ∈ I ^ (m + 1 + 1) := by
        rw [show w i * almost_complex_lattice_automorphic.transpose_relation H.L O i (op i) = -(((diagonal_torus_element_root_group_frobenius H (u₀⁻¹ * u₁) - 1) * Y * E).trace + ((Y - ad H.L O w) * E).trace) by
          linear_combination h0]
        refine neg_mem (add_mem ?_ (trace_in_ideal_from_ideal_matrix (divides_mul_left h_entries_in_ideal)))
        rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one]
        exact trace_in_ideal_from_ideal_matrix (divides_mul_left (divides_mul_pair moller_column_decomposition hY))
      rw [show w i = w i * almost_complex_lattice_automorphic.transpose_relation H.L O i (op i) * Ring.inverse (almost_complex_lattice_automorphic.transpose_relation H.L O i (op i)) by
        rw [mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi), mul_one]]
      exact Ideal.mul_mem_right _ _ hx
    · obtain ⟨mm, ν, cr⟩ := γ.constant_direction_field.matrix_block_embedding hi (base_result_concludes_main_package i)
      obtain ⟨a, ha⟩ := mid cr
      have hwa : H.wt a = H.wt i + H.wt (op i) := H.to_onnf_abbrev i (op i) a ha
      have h_approx_cond_3 : Y ∈ approx_condition_A H O Λ := sub_mem (G_subset three_n_le_gn) (by rw [← diagonal_one]; exact diagonal_mem (zero_mem Λ) _)
      have h_decomp_12 : Y a (op i) = 0 := h_approx_cond_3 a (op i) (by rw [hwa, add_sub_cancel_right]; exact hΛ)
      have h_ad_expand : ad H.L O w a (op i) = w i * (H.L.c i a (op i) : O) := by
        rw [ad_bracket_matrix_expansion, Finset.sum_eq_single i]
        · intro k _ hk
          have : H.L.c k a (op i) = 0 := by
            by_contra hc
            have e := H.to_onnf_abbrev k (op i) a hc
            rw [hwa] at e
            exact hk (H.one k i (add_right_cancel e).symm (by rw [(add_right_cancel e).symm]; exact hi))
          rw [this, Int.cast_zero, mul_zero]
        · simp
      have hx := h_entries_in_ideal a (op i)
      rw [Matrix.sub_apply, h_decomp_12, h_ad_expand, zero_sub] at hx
      have hu := γ.str i a (op i) ha
      rw [show w i = -(-(w i * (H.L.c i a (op i) : O))) * Ring.inverse ((H.L.c i a (op i) : ℤ) : O) by
        rw [neg_neg, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]]
      exact Ideal.mul_mem_right _ _ (neg_mem hx)
  obtain ⟨poly_size_bound, h_height_pair_u_one⟩ := zero_weight_diagonal_integer_span γ.constant_direction_field
  set sl2f_apply_one_point : vec_2 n O := fun j => if H.wt j = 0 then w j else 0 with linear_map_diff
  have vector_entries_in_ideal_2 : vector_entries_in_ideal J sl2f_apply_one_point := fun j => by
    simp only [linear_map_diff]; split_ifs
    · exact hw j
    · exact J.zero_mem
  have valuation_bound_14 : vector_entries_in_ideal (I ^ (m + 1 + 1)) (w - sl2f_apply_one_point) := fun j => by
    simp only [linear_map_diff, Pi.sub_apply]; split_ifs with hj
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact hwr j hj
  set τ : Fin l → O := fun k => ∑ j, sl2f_apply_one_point j * (poly_size_bound j k : O) with tau_def_proof
  have hτ : ∀ k, τ k ∈ J := fun k => Ideal.sum_mem _ fun j _ => J.mul_mem_right _ (vector_entries_in_ideal_2 j)
  have block_sign_matrix : ad H.L O sl2f_apply_one_point = diagonal fun a => ∑ k, (H.wt a k : O) * τ k := by
    ext a b
    rw [ad_bracket_matrix_expansion, diagonal_apply]
    split_ifs with hab
    · subst hab
      have : ∀ j, sl2f_apply_one_point j * (H.L.c j a a : O) = ∑ k, (H.wt a k : O) * (sl2f_apply_one_point j * (poly_size_bound j k : O)) := fun j => by
        by_cases hj : H.wt j = 0
        · rw [h_height_pair_u_one j hj a]; simp only [dotProduct]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · simp [linear_map_diff, hj]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
      simp only [tau_def_proof, Finset.mul_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : H.wt j = 0
      · rw [structure_coefficient_vanishes_at_zero_weight hj hab, Int.cast_zero, mul_zero]
      · simp [linear_map_diff, hj]
  have det_ratio_eq : I ≤ (⊥ : Ideal O).jacobson := IsAdicComplete.le_jacobson_bot I
  let v : Fin l → Oˣ := fun k => (Ideal.mem_jacobson_bot.1 (det_ratio_eq (hJI (hτ k))) 1).unit
  have boolean_component_weight : ∀ k, (v k : O) = 1 + τ k := fun k => by simp [v, add_comm]
  have specialization_condition_convergence : matrix_entries_in_ideal (J * J) (diagonal_torus_element_root_group_frobenius H v - (1 + ad H.L O sl2f_apply_one_point)) := by
    rw [block_sign_matrix, ← diagonal_one, diagonal_add, diagonal_torus_element_root_group_frobenius, diagonal_sub]
    intro a b
    rw [diagonal_apply]
    split_ifs with hab
    · exact product_units_mod_ideal_sq hτ v boolean_component_weight (H.wt a)
    · exact (J * J).zero_mem
  refine ⟨u₁ * v, ?_, ?_⟩
  · rw [← diagonal_mul_2, show diagonal_torus_element_root_group_frobenius H u₁ * diagonal_torus_element_root_group_frobenius H v - diagonal_torus_element_root_group_frobenius H u₀ = diagonal_torus_element_root_group_frobenius H u₁ * ((diagonal_torus_element_root_group_frobenius H v - (1 + ad H.L O sl2f_apply_one_point)) + ad H.L O sl2f_apply_one_point) + (diagonal_torus_element_root_group_frobenius H u₁ - diagonal_torus_element_root_group_frobenius H u₀) by
      noncomm_ring]
    exact divides_add (divides_mul_right (divides_add (divides_mono (le_trans Ideal.mul_le_right hJI) specialization_condition_convergence)
      (divides_mono hJI (ad_map_preserves_ideal_membership vector_entries_in_ideal_2)))) h1
  · rw [← diagonal_mul_2, hMN, h_card_bijection]
    rw [show diagonal_torus_element_root_group_frobenius H u₁ * (1 + Y) - diagonal_torus_element_root_group_frobenius H u₁ * diagonal_torus_element_root_group_frobenius H v = diagonal_torus_element_root_group_frobenius H u₁ * ((Y - ad H.L O w) + ad H.L O (w - sl2f_apply_one_point) - (diagonal_torus_element_root_group_frobenius H v - (1 + ad H.L O sl2f_apply_one_point))) by
      rw [ad_subtractive_simultaneous_diagonalization_lie]; noncomm_ring]
    exact divides_mul_right (divides_sub (divides_add h_entries_in_ideal (ad_map_preserves_ideal_membership valuation_bound_14)) (divides_mono h_period_domain_exists specialization_condition_convergence))
end h_section_58

section section_context_4
open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus
variable {H : graded_structure n l} {Λ : lie_algebra_basis_structure l} {I : Ideal O}

theorem cartan_decomposition_modulo_ideal [IsAdicComplete I O] (γ : graded_hopf_algebra_structure H O) {op : Fin n → Fin n} (base_result_concludes_main_package : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (almost_complex_lattice_automorphic.transpose_relation H.L O i (op i))) (t₀ : sq_matrix n O) (ht₀ : t₀ ∈ T H (⊤ : Subring O))
    (hreg : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) (g : sq_matrix n O) (h_g_dominates : g ∈ G H Λ (⊤ : Subring O))
    (hcg : comparison_condition I g t₀) : ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), comparison_condition I k 1 ∧ k * g = t * k := by
  classical
  obtain ⟨u₀, -, rfl⟩ := mem_torus_iff_diagonal.1 ht₀
  have hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) := by
    intro i hi hΛ
    have h := hreg i hi hΛ
    simp only [diagonal_torus_element_root_group_frobenius, diagonal_apply_eq] at h
    have e : ((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O) * ((prod_pow_units u₀ (H.wt i) : Oˣ) : O) = 1 := by
      rw [← Units.val_mul, ← prod_pow_units_mul, inv_mul_cancel]; simp [prod_pow_units]
    rw [show ((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O) - 1 = -(((prod_pow_units u₀⁻¹ (H.wt i) : Oˣ) : O) * (((prod_pow_units u₀ (H.wt i) : Oˣ) : O) - 1)) by
      linear_combination e]
    exact ((Units.isUnit _).mul h).neg
  have hg : matrix_entries_in_ideal I (g - diagonal_torus_element_root_group_frobenius H u₀) := hcg
  obtain ⟨L, hL, pred_trace⟩ := adic_approximation_trace_vanishing (Λ := Λ) base_result_concludes_main_package hκ hχ hg
  have hsL : ∀ i ∈ filtered_weight_indices H Λ, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => (mem_filtered_weight_indices_iff H Λ i).1 hi
  have h_sq_eq_l : ∀ i ∈ (filtered_weight_indices H Λ).reverse, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => hsL i (List.mem_reverse.1 hi)
  set k := product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ) L
  set k' := product_single_coord_units H (Ring.inverse 2) (filtered_weight_indices H Λ).reverse (-L)
  have degree_le_x : k * k' = 1 := chevalley_element_inverse_product γ.tohypothesis_structure_nonzero_weights _ (fun i hi => (hsL i hi).1) L
  have h_le_k : k' * k = 1 := by
    have := chevalley_element_inverse_product γ.tohypothesis_structure_nonzero_weights (filtered_weight_indices H Λ).reverse (fun i hi => (h_sq_eq_l i hi).1) (-L)
    rwa [List.reverse_reverse, neg_neg] at this
  have hM : conjugation_by_weighted_exponential H Λ g L ∈ G H Λ (⊤ : Subring O) := mul_mem (mul_mem (chevalley_element_in_group _ hsL L) h_g_dominates) (chevalley_element_in_group _ h_sq_eq_l (-L))
  have derivative_support_uniqueness : ∀ m : ℕ, ∃ u₁ : Fin l → Oˣ, matrix_entries_in_ideal I (diagonal_torus_element_root_group_frobenius H u₁ - diagonal_torus_element_root_group_frobenius H u₀) ∧ matrix_entries_in_ideal (I ^ (m + 1)) (conjugation_by_weighted_exponential H Λ g L - diagonal_torus_element_root_group_frobenius H u₁) := by
    intro m
    induction m with
    | zero => exact ⟨u₀, by rw [sub_self]; exact divides_zero, by rw [zero_add, pow_one]; exact conjugation_preserves_ideal_congruence hg hL⟩
    | succ m ih =>
      obtain ⟨u₁, h1, h2⟩ := ih
      exact adic_inductive_lift_step γ base_result_concludes_main_package hκ hM pred_trace h1 h2
  have infimum_related_value : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hoff : ∀ a b, a ≠ b → conjugation_by_weighted_exponential H Λ g L a b = 0 := by
    intro a b hab
    refine IsHausdorff.haus' (I := I) _ fun m => (infimum_related_value _ _ _).2 ?_
    obtain ⟨u₁, -, h2⟩ := derivative_support_uniqueness m
    have := h2 a b
    rw [Matrix.sub_apply, diagonal_torus_element_root_group_frobenius, diagonal_apply_ne _ hab, sub_zero] at this
    rw [sub_zero]
    exact Ideal.pow_le_pow_right m.le_succ this
  have h_det_eq_4 : conjugation_by_weighted_exponential H Λ g L = diagonal fun a => conjugation_by_weighted_exponential H Λ g L a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab, hoff a b hab]
  obtain ⟨M', -, hMM'⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights hM
  have h_approx_cond_3 : conjugation_by_weighted_exponential H Λ g L ∈ approx_condition_A H O {0} := by rw [h_det_eq_4]; exact diagonal_mem (Set.mem_singleton 0) _
  have h_le_submodule : conjugation_by_weighted_exponential H Λ g L ∈ T H (⊤ : Subring O) := γ.tor (group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights hM) hMM' h_approx_cond_3 fun _ => Subring.mem_top _
  refine ⟨k, chevalley_element_in_group _ hsL L, _, h_le_submodule, fun i j => product_units_minus_one_in_ideal _ hL i j, ?_⟩
  rw [conjugation_by_weighted_exponential, mul_assoc, h_le_k, mul_one]
end section_context_4

open almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition.graded_hopf_weight_torus in
theorem adic_conjugation_hensel_lift : ring_closure_property := by
  intro n l H σ
  obtain ⟨c₀, hc₀⟩ := graded_hopp_exists_for_large_factorial σ
  choose op base_result_concludes_main_package h_k_le_d using σ.weight_inverse_exists
  have h_k_z_eq : ∀ i, almost_complex_lattice_automorphic.transpose_relation H.L ℤ i (op i) ≠ 0 := fun i h => h_k_le_d i (by
    have : almost_complex_lattice_automorphic.transpose_relation H.L ℝ i (op i) = ((almost_complex_lattice_automorphic.transpose_relation H.L ℤ i (op i) : ℤ) : ℝ) := by simp [almost_complex_lattice_automorphic.transpose_relation]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, hc1⟩ := Finite.exists_le fun i : Fin n => (almost_complex_lattice_automorphic.transpose_relation H.L ℤ i (op i)).natAbs
  refine ⟨c₀ + c1 + 2, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : graded_hopf_algebra_structure H O := hc₀ _ (by omega) O hu
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (almost_complex_lattice_automorphic.transpose_relation H.L O i (op i)) := fun i _ => by
    have : almost_complex_lattice_automorphic.transpose_relation H.L O i (op i) = ((almost_complex_lattice_automorphic.transpose_relation H.L ℤ i (op i) : ℤ) : O) := by simp [almost_complex_lattice_automorphic.transpose_relation]
    rw [this]
    exact is_unit_mod_p_adic hu (h_k_z_eq i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => cartan_decomposition_modulo_ideal γ base_result_concludes_main_package hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact adic_fixed_point_existence I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy

end almost_complex_lattice_automorphic.algebraic_group_decomposition
