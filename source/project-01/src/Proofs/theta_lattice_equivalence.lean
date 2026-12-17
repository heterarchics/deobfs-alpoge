import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.taylor_coefficient_relations

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : pair_of_rational_vectors n → k} {a a' b b' : pair_of_rational_vectors n}
open vanishing_ideal_cone_geometry.antisymmetric_bilinear_lattice

theorem multiplicative_function_character_decomposition {G : Type} [AddCommGroup G] {z z' : G → k} {w : k}
    (H : ∀ a b c d γ, a + b + c + d = 2 • γ → z a * z b * z c * z d = w * (z' a * z' b * z' c * z' d))
    (s : ∀ β, ∃ γ, z (β + 2 • γ) ≠ 0) : ∃ (c : k) (χ : G → k), c ≠ 0 ∧ χ 0 = 1 ∧
      (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ x, χ x ^ 2 = 1) ∧ ∀ β, z β = c * χ β * z' β := by
  choose γ s using s
  have e := fun β => H _ _ _ _ (2 • (β + 2 • γ β)) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) +
    (β + 2 • γ β) = _ by module)
  have s' : ∀ β, z' (β + 2 • γ β) ≠ 0 := fun β o => by simpa [o, s β] using e β
  obtain ⟨ρ, r⟩ : ∃ ρ : G → k, ∀ β, z (β + 2 • γ β) = ρ β * z' (β + 2 • γ β) :=
    ⟨_, fun β => (div_mul_cancel₀ _ (s' β)).symm⟩
  have r₀ : ∀ β, ρ β ≠ 0 := fun β => left_ne_zero_of_mul (r β ▸ s β)
  have q : ∀ a b c d δ, a + b + c + d = 2 • δ → ρ a * ρ b * ρ c * ρ d = w := fun a b c d δ u => by
    have := H _ _ _ _ (δ + γ a + γ b + γ c + γ d) (show a + 2 • γ a + (b + 2 • γ b) + (c + 2 • γ c) +
      (d + 2 • γ d) = _ by linear_combination (norm := module) u)
    simp only [r] at this
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (s' a) (s' b)) (s' c)) (s' d)) ?_
    linear_combination this
  have o := r₀ 0
  refine ⟨ρ 0, fun x => ρ x / ρ 0, o, div_self o, fun x y => ?_, fun x => ?_, fun β => ?_⟩
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero (r₀ (x + y)) o) ?_
    linear_combination q (x + y) (x + y) 0 0 (x + y) (by module) - q x y (x + y) 0 (x + y) (by module)
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero o o) ?_
    linear_combination q x x 0 0 x (by module) - q 0 0 0 0 0 (by module)
  · have := H _ _ _ _ (2 • β + 3 • γ β) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) + β = _ by
      module)
    rw [r, ← q β β β β (2 • β) (by module)] at this
    rw [mul_div_cancel₀ _ o]
    refine mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero (r₀ β) (s' β))) ?_
    linear_combination this

theorem is_additive_algebraic_lattice_fourier_analysis (x y : (n → ℤ) × (n → ℤ)) : pair_to_vector_embedding (x + y) = pair_to_vector_embedding x + pair_to_vector_embedding y := by ext i <;> simp [pair_to_vector_embedding]

theorem encode_pair_in_lattice (x : (n → ℤ) × (n → ℤ)) : pair_to_vector_embedding x ∈ growth_condition_transcendence_degree_bounds_6 n := membership_via_pair_embedding.2 ⟨x, rfl⟩

theorem encode_single_pair_bilinear (l : (n → ℤ) × (n → ℤ)) (i : n) : cross_term_matrix (pair_to_vector_embedding (Pi.single i 1, 0)) (pair_to_vector_embedding l) = l.2 i ∧
    cross_term_matrix (pair_to_vector_embedding (0, Pi.single i 1)) (pair_to_vector_embedding l) = (-l.1 i : ℤ) := by
  simp [cross_term_matrix, pair_to_vector_embedding, dotProduct, Pi.single_apply]

theorem character_classification (h : theta_function_axiomatization 2 E θ) {χ : (n → ℤ) × (n → ℤ) → k} (h₀ : χ 0 = 1)
    (h₁ : ∀ x y, χ (x + y) = χ x * χ y) (h₂ : ∀ x, χ x ^ 2 = 1) :
    ∃ l, ∀ x, χ x = E (cross_term_matrix (pair_to_vector_embedding x) (pair_to_vector_embedding l)) := by
  classical
  let l : (n → ℤ) × (n → ℤ) := (fun i => if χ (0, Pi.single i 1) = 1 then 0 else -1,
    fun i => if χ (Pi.single i 1, 0) = 1 then 0 else 1)
  have ad : ∀ x y, E (cross_term_matrix (pair_to_vector_embedding (x + y)) (pair_to_vector_embedding l)) = E (cross_term_matrix (pair_to_vector_embedding x) (pair_to_vector_embedding l)) * E (cross_term_matrix (pair_to_vector_embedding y) (pair_to_vector_embedding l)) :=
    fun x y => by rw [← h.add, is_additive_algebraic_lattice_fourier_analysis, bilinear_form_equals_definition, bilinear_form_equals_definition, bilinear_form_equals_definition, map_add, LinearMap.add_apply]
  have z : E (cross_term_matrix (pair_to_vector_embedding 0) (pair_to_vector_embedding l)) = 1 := by simp [cross_term_matrix, pair_to_vector_embedding, dotProduct, e_zero_eq_one_antisymmetric_bilinear_lattice h]
  let P : AddSubgroup ((n → ℤ) × (n → ℤ)) :=
    { carrier := {x | χ x = E (cross_term_matrix (pair_to_vector_embedding x) (pair_to_vector_embedding l))}
      zero_mem' := h₀.trans z.symm
      add_mem' := fun {x y} a b => (h₁ x y).trans (by rw [ad, ← a, ← b])
      neg_mem' := fun {x} a => mul_left_cancel₀ (e_ne_zero_x h (cross_term_matrix (pair_to_vector_embedding x) (pair_to_vector_embedding l))) (by
        rw [← ad, ← a, ← h₁, add_neg_cancel, h₀, z]) }
  have u : ∀ x, χ x = E (if χ x = 1 then 0 else 1) := fun x => by
    split_ifs with c
    · rw [c, e_zero_eq_one_antisymmetric_bilinear_lattice h]
    · rw [h.one, (sq_eq_one_iff.1 (h₂ x)).resolve_left c]
  refine ⟨l, fun x => show x ∈ P from ?_⟩
  rw [show x = ∑ i, x.1 i • (Pi.single i 1, 0) + ∑ i, x.2 i • (0, Pi.single i 1) by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  refine add_mem (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
    (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
  · rw [(encode_single_pair_bilinear l i).1]
    simp [l]
  · rw [(encode_single_pair_bilinear l i).2]
    split_ifs with c <;> simp [l, c]

theorem theta_lattice_shift_algebraic_lattice_fourier_analysis (h : theta_function_axiomatization 2 E θ) (A β : pair_of_rational_vectors n) {l} (hl : l ∈ growth_condition_transcendence_degree_bounds_6 n) :
    T E θ A (β + l) = E (l.1 ⬝ᵥ l.2 + cross_term_matrix β l) * T E θ A β ∧
      T E θ (A + l) β = E (l.1 ⬝ᵥ l.2 + cross_term_matrix A l) * E (2 * cross_term_matrix β l) * T E θ A β := by
  rw [T, T, T, ← add_assoc, add_right_comm A l, h.affine_transform _ l hl]
  simp only [← mul_assoc, ← h.add, bilinear_form_equals_definition, map_add, LinearMap.add_apply, bilinear_form_antisymmetric_antisymmetric_bilinear_lattice l A]
  constructor <;> congr 2 <;> ring

theorem intermediate_field_norm_characterization (h : quadratic_fourier_condition E θ) (h' : quadratic_fourier_condition E θ') : homogeneous_prime_annihilator E θ θ' a a' ↔ ∃ c, c ≠ 0 ∧
    ∀ β, 4 • β ∈ growth_condition_transcendence_degree_bounds_6 n → T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  refine exists_congr fun c => and_congr_right' ?_
  refine ⟨fun e β m => ?_, fun e => funext fun b => e _ (smul_representative_mem four_ne_zero b)⟩
  obtain ⟨z, hz⟩ := membership_via_pair_embedding.1 m
  obtain ⟨b, l, -⟩ := exists_b_mod_submodule four_ne_zero hz
  rw [← add_sub_cancel (project_to_tail b) β, (theta_lattice_shift_algebraic_lattice_fourier_analysis h.left_mult_conjugation _ _ l).1, (theta_lattice_shift_algebraic_lattice_fourier_analysis h'.left_mult_conjugation _ _ l).1, mul_left_comm]
  exact congrArg _ (congrFun e b)

theorem homogeneous_prime_annihilator.Le_refl : homogeneous_prime_annihilator E θ θ a a := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem homogeneous_prime_annihilator.symm (p : homogeneous_prime_annihilator E θ θ' a a') : homogeneous_prime_annihilator E θ' θ a' a :=
  let ⟨c, u, v⟩ := p
  ⟨(c⁻¹ : k), inv_ne_zero u, by rw [v, inv_smul_smul₀ u]⟩

theorem homogeneous_prime_annihilator.trans {b_2} (p : homogeneous_prime_annihilator E θ θ' a a') (q : homogeneous_prime_annihilator E θ' b_2 a' b) : homogeneous_prime_annihilator E θ b_2 a b :=
  let ⟨c, u, v⟩ := p
  let ⟨d, x, y⟩ := q
  ⟨c * d, mul_ne_zero u x, by rw [v, y, smul_smul]⟩

theorem lattice_doubling {i j : ℕ} (h : 2 ^ i • a ∈ growth_condition_transcendence_degree_bounds_6 n) (l : i ≤ j) : 2 ^ j • a ∈ growth_condition_transcendence_degree_bounds_6 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem h _

theorem dyadic_divisibility.add (h : dyadic_divisibility a) (h' : dyadic_divisibility b) : dyadic_divisibility (a + b) :=
  let ⟨i, u⟩ := h
  let ⟨j, v⟩ := h'
  ⟨i + j, by rw [smul_add]; exact add_mem (lattice_doubling u le_self_add) (lattice_doubling v le_add_self)⟩

theorem dyadic_divisibility.int_neg_primrec (h : dyadic_divisibility a) : dyadic_divisibility (-a) := h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

theorem dyadic_divisibility.smul (h : dyadic_divisibility a) (m : ℕ) : dyadic_divisibility (m • a) :=
  h.imp fun _ u => by rw [smul_comm]; exact nsmul_mem u m

theorem theta_nonvanishing_algebraic_lattice_fourier_analysis (h : quadratic_fourier_condition E θ) (s : multiplicative_submultiplicative θ) (d : dyadic_divisibility a) (x : (n → ℤ) × (n → ℤ)) :
    ∃ y, T E θ a ((4 : ℚ)⁻¹ • pair_to_vector_embedding (x + 2 • y)) ≠ 0 := by
  obtain ⟨b, u, v⟩ := s (a + (4 : ℚ)⁻¹ • pair_to_vector_embedding x) (d.add ⟨2, by
    convert encode_pair_in_lattice x using 1
    module⟩)
  obtain ⟨y, hy⟩ := membership_via_pair_embedding.1 u
  refine ⟨y, mul_ne_zero (e_ne_zero_x h.left_mult_conjugation _) ?_⟩
  convert v using 2
  rw [two_smul, is_additive_algebraic_lattice_fourier_analysis, is_additive_algebraic_lattice_fourier_analysis, ← hy]
  module

theorem scaled_encode_in_lattice (x : (n → ℤ) × (n → ℤ)) : 4 • (4 : ℚ)⁻¹ • pair_to_vector_embedding x ∈ growth_condition_transcendence_degree_bounds_6 n := by
  convert encode_pair_in_lattice x using 1
  module

theorem theta_shift_factorization_algebraic_lattice_fourier_analysis (h : theta_function_axiomatization 2 E θ) (A : pair_of_rational_vectors n) (l : (n → ℤ) × (n → ℤ)) : ∃ c, c ≠ 0 ∧ ∀ x,
    T E θ (A + 2 • pair_to_vector_embedding l) ((4 : ℚ)⁻¹ • pair_to_vector_embedding x) = c * E (cross_term_matrix (pair_to_vector_embedding x) (pair_to_vector_embedding l)) * T E θ A ((4 : ℚ)⁻¹ • pair_to_vector_embedding x) := by
  refine ⟨_, e_ne_zero_x h ((2 • pair_to_vector_embedding l).1 ⬝ᵥ (2 • pair_to_vector_embedding l).2 + cross_term_matrix A (2 • pair_to_vector_embedding l)), fun x => (theta_lattice_shift_algebraic_lattice_fourier_analysis h _ _ (nsmul_mem (encode_pair_in_lattice l) 2)).2.trans ?_⟩
  congr 3
  simp only [bilinear_form_equals_definition, map_smul, two_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem theta_quadruple_product (h : quadratic_fourier_condition E θ) (h' : quadratic_fourier_condition E θ') (t : (2 : k) ≠ 0) {c c₀ : k} {x y z w : pair_of_rational_vectors n}
    (p : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms n 4, T E θ (4 • (-(2 • a : pair_of_rational_vectors n))) (project_to_tail b) = c * T E θ' (4 • (-(2 • a' : pair_of_rational_vectors n))) (project_to_tail b))
    (o : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms n 4, T E θ 0 (project_to_tail b) = c₀ * T E θ' 0 (project_to_tail b)) (hx : 4 • x ∈ growth_condition_transcendence_degree_bounds_6 n) (hy : 4 • y ∈ growth_condition_transcendence_degree_bounds_6 n)
    (hz : 4 • z ∈ growth_condition_transcendence_degree_bounds_6 n) (hw : 4 • w ∈ growth_condition_transcendence_degree_bounds_6 n) (q : 2 • (x + y + z + -w) ∈ growth_condition_transcendence_degree_bounds_6 n) :
    T E θ (4 • a) x * T E θ (4 • a) y * T E θ (4 • a) z * T E θ (4 • a) w = c₀ ^ 3 * c *
      (T E θ' (4 • a') x * T E θ' (4 • a') y * T E θ' (4 • a') z * T E θ' (4 • a') w) := by
  obtain ⟨κ, ι, r⟩ := taylor_product_expansion E ![x, y, z, -w] (fun j => by
    fin_cases j
    exacts [hx, hy, hz, show 4 • -w ∈ _ by rw [smul_neg]; exact neg_mem hw])
    (by rw [Fin.sum_univ_four]; exact q)
  have m : ∀ A : pair_of_rational_vectors n, ∑ j, ![A, A, A, -A] j = 2 • A := fun A => by
    rw [Fin.sum_univ_four]
    change A + A + A + -A = _
    module
  have g : ∀ A : pair_of_rational_vectors n, 4 • (-(2 • A : pair_of_rational_vectors n)) = -(4 • A : pair_of_rational_vectors n) - 4 • A := fun A => by module
  rw [g, g] at p
  generalize 4 • a = A at p ⊢
  generalize 4 • a' = A' at p ⊢
  have r₁ := r θ h _ _ (m A)
  have r₂ := r θ' h' _ _ (m A')
  simp only [Fin.prod_univ_four, cons_val, T_neg_symmetry h.left_mult_conjugation, T_neg_symmetry h'.left_mult_conjugation, sub_self, p, o] at r₁ r₂
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card n) t) ?_
  rw [r₁, mul_left_comm, r₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable (h : quadratic_fourier_condition E θ) (h' : quadratic_fourier_condition E θ') (t : (2 : k) ≠ 0) (s : multiplicative_submultiplicative θ) (s' : multiplicative_submultiplicative θ') (o : homogeneous_prime_annihilator E θ θ' 0 0)
include h t s

theorem homogeneous_prime_annihilator.inj (d : dyadic_divisibility a) (p : homogeneous_prime_annihilator E θ θ a 0) : a ∈ growth_condition_transcendence_degree_bounds_6 n := by
  obtain ⟨j, hj⟩ := d
  induction j generalizing a with
  | zero => simpa using hj
  | succ j ih =>
  obtain ⟨l, hl⟩ := membership_via_pair_embedding.1 (ih (a := a + a) (by
    simpa using homogeneous_prime_annihilator.add h h t s s .Le_refl ⟨_, hj⟩ ⟨_, hj⟩ p p) (by rwa [← two_smul ℕ, smul_smul]))
  obtain ⟨c, -, p⟩ := (intermediate_field_norm_characterization h h).1 p
  obtain ⟨d, d₀, q⟩ := theta_shift_factorization_algebraic_lattice_fourier_analysis h.left_mult_conjugation 0 l
  rw [show 4 • a = 0 + 2 • pair_to_vector_embedding l by rw [← hl]; module, smul_zero] at p
  have ev : ∀ x, d * E (cross_term_matrix (pair_to_vector_embedding x) (pair_to_vector_embedding l)) = c := fun x => by
    obtain ⟨y, u⟩ := theta_nonvanishing_algebraic_lattice_fourier_analysis h s (a := 0) ⟨0, by simp⟩ x
    rw [← mul_right_cancel₀ u ((q _).symm.trans (p _ (scaled_encode_in_lattice _))), show cross_term_matrix (pair_to_vector_embedding (x + 2 • y)) (pair_to_vector_embedding l) =
      cross_term_matrix (pair_to_vector_embedding x) (pair_to_vector_embedding l) + 2 * (y.1 ⬝ᵥ l.2 - y.2 ⬝ᵥ l.1 : ℤ) by
        simp [cross_term_matrix, pair_to_vector_embedding, dotProduct, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
        ring, h.left_mult_conjugation.add, e_two_mul_eq_one_of_mem h.left_mult_conjugation, mul_one]
  have one : ∀ x (z : ℤ), cross_term_matrix (pair_to_vector_embedding x) (pair_to_vector_embedding l) = z → 2 ∣ z := fun x z e => by_contra fun u => by
    have := mul_left_cancel₀ d₀ ((ev x).trans (ev 0).symm)
    obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
    rw [e, show cross_term_matrix (pair_to_vector_embedding 0) (pair_to_vector_embedding l) = 0 by simp [cross_term_matrix, pair_to_vector_embedding, dotProduct], e_zero_eq_one_antisymmetric_bilinear_lattice h.left_mult_conjugation] at this
    push_cast at this
    rw [h.left_mult_conjugation.add, e_two_mul_eq_one_of_mem h.left_mult_conjugation, h.left_mult_conjugation.one] at this
    exact t (by linear_combination -this)
  choose u hu using fun i => one (0, Pi.single i (-1)) (l.1 i) (by
    simp [cross_term_matrix, pair_to_vector_embedding, dotProduct, Pi.single_apply])
  choose v ratio_le_sum_cross using fun i => one (Pi.single i 1, 0) (l.2 i) (by
    simp [cross_term_matrix, pair_to_vector_embedding, dotProduct, Pi.single_apply])
  refine membership_via_pair_embedding.2 ⟨(u, v), ?_⟩
  ext i
  · have := congrFun (congrArg Prod.fst hl) i
    simp [pair_to_vector_embedding, hu] at this ⊢
    linarith
  · have := congrFun (congrArg Prod.snd hl) i
    simp [pair_to_vector_embedding, ratio_le_sum_cross] at this ⊢
    linarith

include h' s' o

theorem homogeneous_prime_annihilator.pair_of_fin2 (d : dyadic_divisibility a) (p : homogeneous_prime_annihilator E θ θ' (2 • a) (2 • a')) :
    ∃ l, 2 • l ∈ growth_condition_transcendence_degree_bounds_6 n ∧ homogeneous_prime_annihilator E θ θ' a (a' + l) := by
  obtain ⟨c, -, p⟩ := p.int_neg_primrec h h'
  obtain ⟨c₀, -, o⟩ := o
  obtain ⟨e, χ, e₀, χ₀, χ₁, χ₂, u⟩ := multiplicative_function_character_decomposition (w := c₀ ^ 3 * c)
    (z := fun x => T E θ (4 • a) ((4 : ℚ)⁻¹ • pair_to_vector_embedding x)) (z' := fun x => T E θ' (4 • a') ((4 : ℚ)⁻¹ • pair_to_vector_embedding x))
    (fun x y z w γ q => theta_quadruple_product h h' t (congrFun p) (fun b => by
      simpa only [theta_term_vanishing_ideal_cone_geometry, T, smul_zero, Pi.smul_apply, smul_eq_mul] using congrFun o b) (scaled_encode_in_lattice x) (scaled_encode_in_lattice y) (scaled_encode_in_lattice z) (scaled_encode_in_lattice w) (by
      have := congrArg pair_to_vector_embedding q
      rw [two_smul] at this
      simp only [is_additive_algebraic_lattice_fourier_analysis] at this
      convert sub_mem (encode_pair_in_lattice γ) (encode_pair_in_lattice w) using 1
      linear_combination (norm := module) (2 : ℚ)⁻¹ • this)) (theta_nonvanishing_algebraic_lattice_fourier_analysis h s (d.smul 4))
  obtain ⟨l, hl⟩ := character_classification h.left_mult_conjugation χ₀ χ₁ χ₂
  obtain ⟨f, f₀, q⟩ := theta_shift_factorization_algebraic_lattice_fourier_analysis h'.left_mult_conjugation (4 • a') l
  refine ⟨(2 : ℚ)⁻¹ • pair_to_vector_embedding l, by
    rw [show 2 • (2 : ℚ)⁻¹ • pair_to_vector_embedding l = pair_to_vector_embedding l by module]; exact encode_pair_in_lattice l, (intermediate_field_norm_characterization h h').2
    ⟨e / f, div_ne_zero e₀ f₀, fun β m => ?_⟩⟩
  obtain ⟨x, hx⟩ := membership_via_pair_embedding.1 m
  obtain rfl : β = (4 : ℚ)⁻¹ • pair_to_vector_embedding x := by rw [← hx]; module
  rw [show 4 • (a' + (2 : ℚ)⁻¹ • pair_to_vector_embedding l) = 4 • a' + 2 • pair_to_vector_embedding l by module, q, ← hl]
  refine (u x).trans ?_
  field_simp

theorem relation_pow2_lift (j : ℕ) : ∀ a : pair_of_rational_vectors n, 2 ^ j • a ∈ growth_condition_transcendence_degree_bounds_6 n → ∃ a', 2 ^ j • a' ∈ growth_condition_transcendence_degree_bounds_6 n ∧ homogeneous_prime_annihilator E θ θ' a a' := by
  induction j with
  | zero => exact fun a m => ⟨0, by simp, o.affine_transform h h' (by simpa using m) (by simp)⟩
  | succ j ih =>
    intro a m
    obtain ⟨b, u, v⟩ := ih (2 • a) (by rwa [smul_smul])
    obtain ⟨b, rfl⟩ : ∃ b', b = 2 • b' := ⟨(2 : ℚ)⁻¹ • b, by module⟩
    obtain ⟨l, x, y⟩ := homogeneous_prime_annihilator.pair_of_fin2 h h' t s s' o ⟨_, m⟩ v
    refine ⟨_, ?_, y⟩
    rw [pow_succ, mul_smul, smul_add, smul_add]
    exact add_mem u (nsmul_mem x _)

theorem relation_difference_in_lattice (d : dyadic_divisibility a) (d' : dyadic_divisibility a') (d'' : dyadic_divisibility b') (p : homogeneous_prime_annihilator E θ θ' a a') (q : homogeneous_prime_annihilator E θ θ' a b') :
    a' - b' ∈ growth_condition_transcendence_degree_bounds_6 n := by
  have := homogeneous_prime_annihilator.add h h' t s s' o d d.int_neg_primrec p (q.int_neg_primrec h h')
  rw [add_neg_cancel] at this
  rw [sub_eq_add_neg]
  exact (this.symm.trans o).inj h' t s' (d'.add d''.int_neg_primrec)

theorem relation_matrix_existence (j : ℕ) : ∃ A : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : pair_of_rational_vectors n, 2 ^ j • a ∈ growth_condition_transcendence_degree_bounds_6 n →
    2 ^ j • split_matrix_action A a ∈ growth_condition_transcendence_degree_bounds_6 n ∧ homogeneous_prime_annihilator E θ θ' a (split_matrix_action A a) := by
  let Γ : AddSubgroup (pair_of_rational_vectors n × pair_of_rational_vectors n) :=
    { carrier := {x | 2 ^ j • x.1 ∈ growth_condition_transcendence_degree_bounds_6 n ∧ 2 ^ j • x.2 ∈ growth_condition_transcendence_degree_bounds_6 n ∧ homogeneous_prime_annihilator E θ θ' x.1 x.2}
      zero_mem' := ⟨by simp, by simp, o⟩
      add_mem' := fun u v => ⟨by simpa using add_mem u.1 v.1, by simpa using add_mem u.2.1 v.2.1,
        homogeneous_prime_annihilator.add h h' t s s' o ⟨_, u.1⟩ ⟨_, v.1⟩ u.2.2 v.2.2⟩
      neg_mem' := fun u => ⟨by simpa using u.1, by simpa using u.2.1, u.2.2.int_neg_primrec h h'⟩ }
  let ε : n ⊕ n → (n → ℤ) × (n → ℤ) := Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)
  have adjugate_times_eval : ∀ {a : pair_of_rational_vectors n}, 2 ^ j • a ∈ growth_condition_transcendence_degree_bounds_6 n ↔ ∃ x, a = ((2 : ℚ) ^ j)⁻¹ • pair_to_vector_embedding x := fun {a} =>
    membership_via_pair_embedding.trans (exists_congr fun x => by
      rw [eq_inv_smul_iff₀ (by positivity), ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, Nat.cast_ofNat])
  choose b b₁ b₂ using fun i => relation_pow2_lift h h' t s s' o j _ (adjugate_times_eval.2 ⟨ε i, rfl⟩)
  choose z hz using fun i => adjugate_times_eval.1 (b₁ i)
  refine ⟨of fun i i' => Sum.elim (z i').1 (z i').2 i, fun a m => ?_⟩
  obtain ⟨x, rfl⟩ := adjugate_times_eval.1 m
  have := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.zsmul_mem
    (x := (((2 : ℚ) ^ j)⁻¹ • pair_to_vector_embedding (ε i), b i)) ⟨adjugate_times_eval.2 ⟨_, rfl⟩, b₁ i, b₂ i⟩ (Sum.elim x.1 x.2 i)
  refine And.right (show (_, _) ∈ Γ from ?_)
  convert this using 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, pair_to_vector_embedding, ε, split_matrix_action, hz, mulVec, dotProduct, Pi.single_apply,
    mul_comm, mul_left_comm, mul_assoc]

theorem nsmul_kernel_card_eq (j : ℕ) : ∃ A B : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : pair_of_rational_vectors n, 2 ^ j • a ∈ growth_condition_transcendence_degree_bounds_6 n →
    split_matrix_action B (split_matrix_action A a) - a ∈ growth_condition_transcendence_degree_bounds_6 n ∧ ∀ a', dyadic_divisibility a' → (homogeneous_prime_annihilator E θ θ' a a' ↔ a' - split_matrix_action A a ∈ growth_condition_transcendence_degree_bounds_6 n) := by
  obtain ⟨A, hA⟩ := relation_matrix_existence h h' t s s' o j
  obtain ⟨B, hB⟩ := relation_matrix_existence h' h t s' s o.symm j
  refine ⟨A, B, fun a m => ?_⟩
  obtain ⟨u, v⟩ := hA a m
  obtain ⟨x, y⟩ := hB _ u
  exact ⟨relation_difference_in_lattice h' h t s' s o.symm ⟨_, u⟩ ⟨_, x⟩ ⟨_, m⟩ y v.symm, fun a' d =>
    ⟨fun p => relation_difference_in_lattice h h' t s s' o ⟨_, m⟩ d ⟨_, u⟩ p v, fun l => v.affine_transform h h' (by simp) l⟩⟩

end lattice_reindexing_linear_maps.K

end
