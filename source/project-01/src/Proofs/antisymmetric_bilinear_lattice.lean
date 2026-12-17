import Proofs.theta_function_lattice_3

namespace vanishing_ideal_cone_geometry

open Matrix MvPolynomial ring_automorphism_lifting.K
namespace antisymmetric_bilinear_lattice

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : pair_of_rational_vectors n → k}

def antisymmetric_bilinear_form (n : Type) [Fintype n] : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ cross_term_matrix
  (fun a b c => by simp only [cross_term_matrix, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by simp only [cross_term_matrix, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [cross_term_matrix, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by simp only [cross_term_matrix, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem bilinear_form_equals_definition (a b : pair_of_rational_vectors n) : cross_term_matrix a b = antisymmetric_bilinear_form n a b := rfl

omit [DecidableEq n] in
theorem bilinear_form_antisymmetric_antisymmetric_bilinear_lattice (a b : pair_of_rational_vectors n) : antisymmetric_bilinear_form n a b = -antisymmetric_bilinear_form n b a := by
  simp only [← bilinear_form_equals_definition, cross_term_matrix, dotProduct_comm a.1, dotProduct_comm a.2]; ring

def pair_to_vector_embedding (z : (n → ℤ) × (n → ℤ)) : pair_of_rational_vectors n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem membership_via_pair_embedding {l : pair_of_rational_vectors n} : l ∈ growth_condition_transcendence_degree_bounds_6 n ↔ ∃ z, l = pair_to_vector_embedding z := by
  simp only [growth_condition_transcendence_degree_bounds_6, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem scalar_mul_via_pair_embedding {m : ℕ} (hm : m ≠ 0) (b : extended_index_type_sieve_bilinear_intersection_axioms n m) :
    m • project_to_tail b = pair_to_vector_embedding (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [project_to_tail, pair_to_vector_embedding] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem smul_representative_mem {m : ℕ} (hm : m ≠ 0) (b : extended_index_type_sieve_bilinear_intersection_axioms n m) : m • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 n :=
  membership_via_pair_embedding.2 ⟨_, scalar_mul_via_pair_embedding hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem sos_in_witt_class {a : pair_of_rational_vectors n} (h : r • a ∈ growth_condition_transcendence_degree_bounds_6 n) : r ^ 2 • a ∈ growth_condition_transcendence_degree_bounds_6 n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem exists_b_mod_submodule {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : pair_of_rational_vectors n} (h : m • β = pair_to_vector_embedding z) :
    ∃ b : extended_index_type_sieve_bilinear_intersection_axioms n m, β - project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 n ∧ ∀ i, ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), membership_via_pair_embedding.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [pair_to_vector_embedding] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [pair_to_vector_embedding] using congrFun (congrArg Prod.snd h) i)

def T (e : ℚ → k) (θ : pair_of_rational_vectors n → k) (A β : pair_of_rational_vectors n) : k := e (cross_term_matrix β A) * θ (A + β)

variable (h : theta_function_axiomatization r e θ)
include h

theorem e_zero_eq_one_antisymmetric_bilinear_lattice : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem e_ne_zero_x (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, e_zero_eq_one_antisymmetric_bilinear_lattice h]))

theorem e_product_to_sum_antisymmetric_bilinear_lattice {J : Type} (s : Finset J) (f : J → ℚ) : ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero_eq_one_antisymmetric_bilinear_lattice h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem e_two_mul_eq_one_of_mem (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [e_zero_eq_one_antisymmetric_bilinear_lattice h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by push_cast; ring] at this
    rw [← this, ih]

theorem T_neg_symmetry (A β : pair_of_rational_vectors n) : T e θ (-A) (-β) = T e θ A β := by
  rw [T, T, ← neg_add, h.even, bilinear_form_equals_definition, bilinear_form_equals_definition]
  simp

theorem T_zero_left (β : pair_of_rational_vectors n) : T e θ 0 β = θ β := by
  rw [T, bilinear_form_equals_definition, map_zero, e_zero_eq_one_antisymmetric_bilinear_lattice h, zero_add, one_mul]

theorem T_lattice_shift_proportional {β β' : pair_of_rational_vectors n} (hl : β - β' ∈ growth_condition_transcendence_degree_bounds_6 n) :
    ∃ u, u ≠ 0 ∧ ∀ A, T e θ A β = u * T e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + cross_term_matrix β' l), e_ne_zero_x h _, fun A => ?_⟩
  rw [T, T, ← add_assoc, h.affine_transform _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [bilinear_form_equals_definition, map_add, LinearMap.add_apply, bilinear_form_antisymmetric_antisymmetric_bilinear_lattice l A]
  congr 2
  ring

theorem taylor_product_expansion (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J] (left_kernel_of_one_minus_eps : Fintype.card J = 2 * r)
    (β : J → pair_of_rational_vectors n) (h₁ : ∀ j, r ^ 2 • β j ∈ growth_condition_transcendence_degree_bounds_6 n) (h₂ : r • ∑ j, β j ∈ growth_condition_transcendence_degree_bounds_6 n) :
    ∃ (κ : extended_index_type_sieve_bilinear_intersection_axioms n r → k) (ι : extended_index_type_sieve_bilinear_intersection_axioms n r → J → extended_index_type_sieve_bilinear_intersection_axioms n (r ^ 2)), ∀ (A : J → pair_of_rational_vectors n) (B : pair_of_rational_vectors n),
      ∑ j, A j = r • B → ∏ j, T e θ (A j) (β j) = ∑ b, κ b * ∏ j, T e θ (A j - B) (project_to_tail (ι b j)) := by
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.differentiable_division_holds
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ poly_f]⟩
  have : ∀ (b : extended_index_type_sieve_bilinear_intersection_axioms n r) j, ∃ i : extended_index_type_sieve_bilinear_intersection_axioms n (r ^ 2), ∃ u, ∀ A,
      T e θ A (β j - δ + project_to_tail b) = u * T e θ A (project_to_tail i) := fun b j => by
    obtain ⟨z, hz⟩ := membership_via_pair_embedding.1 (show r ^ 2 • (β j - δ + project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by rwa [sq, mul_smul, ← hδ])) (sos_in_witt_class (smul_representative_mem hr b)))
    obtain ⟨i, h1, -⟩ := exists_b_mod_submodule (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := T_lattice_shift_proportional h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - cross_term_matrix (project_to_tail b) (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq left_kernel_of_one_minus_eps).symm
  have s1 : ∀ (A : J → pair_of_rational_vectors n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, left_kernel_of_one_minus_eps]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j => θ (A j - B + (β j - δ) + project_to_tail (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ poly_f]
    abel
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib, e_product_to_sum_antisymmetric_bilinear_lattice h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phi_preserves_sum_condition := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [T, Finset.prod_mul_distrib, e_product_to_sum_antisymmetric_bilinear_lattice h, ← add_assoc] at phi_preserves_sum_condition
  simp only [← add_assoc, add_sub_assoc'] at phi_preserves_sum_condition ⊢
  rw [mul_assoc _ (∏ j, u b j), ← phi_preserves_sum_condition]
  have bounded_rational_projection_from_linear_map : ∑ j, cross_term_matrix (β j) (A j) + (c b + cross_term_matrix (project_to_tail b) (-(r • (B + δ)))) =
      c b - cross_term_matrix (project_to_tail b) (r • δ) + ∑ j, cross_term_matrix (β j - δ + project_to_tail b) (A j - B) := by
    simp only [bilinear_form_equals_definition, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, left_kernel_of_one_minus_eps]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, bounded_rational_projection_from_linear_map, h.add]
  ring

end antisymmetric_bilinear_lattice

open antisymmetric_bilinear_lattice
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : pair_of_rational_vectors (Fin 2) → k}
end vanishing_ideal_cone_geometry
