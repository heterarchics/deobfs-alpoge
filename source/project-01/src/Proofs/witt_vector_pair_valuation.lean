import Proofs.complex_structure_sym_algebra
import Proofs.integrality_divisibility
import Proofs.symmetric_form_smul

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

variable {h j m n r t : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν : ℂ} {R : Subring ℂ} {z : V (Fin h)}
  {v w : V (Fin h) →ₗ[ℝ] V (Fin h)} {A : ValuationSubring ℂ}

theorem is_denominator.integrality {ι : Type} {x : ι → ℂ} {ν' : ℂ} (p : is_denominator R x ν) (q : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R :=
  have ⟨_, _, i, i₀, k⟩ := p
  div_mul_div_cancel₀ i₀ ▸ R.mul_mem k (q i)

variable (W v w n) in
structure WittVectorPair : Prop where
  left : complex_integral_linear_map W v
  right : complex_integral_linear_map W w
  adjoint : ∀ a c, sym (w a) c = sym a (v c)
  square : ∀ a, v (w (v a)) = n • v a

namespace WittVectorPair

theorem symm (p : WittVectorPair n W v w) : WittVectorPair n W w v := by
  have adj (a c) : sym (v a) c = sym a (w c) := by rw [sym_antisymmetric_theta_exponential_symmetry, ← p.adjoint, ← sym_antisymmetric_theta_exponential_symmetry]
  refine ⟨p.right, p.left, adj, fun a => sym_injective_matrix_quadratic_forms fun c => ?_⟩
  rw [p.adjoint, adj, p.adjoint, p.square, sym_smul_left_matrix_quadratic_forms, sym_smul_right_matrix_quadratic_forms, p.adjoint]

theorem sym_expansion (p : WittVectorPair n W v w) (m : ℕ) (a c) :
    sym ((n + m) • a - 2 • w (v a)) ((n + m) • c - 2 • w (v c)) + 4 * m * sym (v a) (v c) = (n + m) ^ 2 * sym a c := by
  have sub (a b c : V (Fin h)) : sym (a - b) c = sym a c - sym b c ∧ sym c (a - b) = sym c a - sym c b := by
    constructor <;> simp [sym] <;> ring
  simp only [sub, sym_smul_left_matrix_quadratic_forms, sym_smul_right_matrix_quadratic_forms, p.adjoint, p.square, ← p.symm.adjoint a]
  push_cast
  ring

theorem integrality [IsLocalRing R] (p : WittVectorPair n W v w) (hW : symmetric_positive_definite_imaginary W) (b : integrality_condition_matrix_quadratic_forms_2 r W κ R) (hr : 2 ≤ r) {B G}
    (hG : modular_form_like_structure W R r t B G) {c : ℕ} (ht : Even (r * (n + m) + t + r)) (hc : (n + m) ^ 2 + c = (r ^ j) ^ 2)
    (hB : ∀ a a', B a a' = 4 * m * sym (v a) (v a') + c * sym a a')
    (hz : is_denominator R (scaled_lattice_function_definition W κ (r ^ 2) z) ν) (l) :
    scaled_lattice_function_definition W κ (r ^ 2) ((n + m) • z - 2 • w (v z)) l * G z / ν ^ (r ^ j) ^ 2 ∈ R :=
  (((p.right.comp p.left).shifted_matrix_quadratic_forms hW b (by omega) (n + m) l).mul hG).integrality hW b hr ht (fun a a' => by
    rw [Pi.add_apply, Pi.add_apply, hB, ← add_assoc, ← hc]
    exact (congrArg (· + _) (p.sym_expansion m a a')).trans (by push_cast; ring)) hz

end WittVectorPair

theorem parity_of_n_plus_c_equals_r_j {c : ℕ} (e : n ^ 2 + c = (r ^ j) ^ 2) : Even (r * n + c * (r * 1) + r) := by
  rw [show r * n + c * (r * 1) + r = r * (n + c + 1) by ring, Nat.even_mul, or_iff_not_imp_left,
    Nat.not_even_iff_odd, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add, ← Nat.odd_pow_iff two_ne_zero (n := n),
    ← Nat.odd_add, e]
  exact fun o => o.pow.pow

theorem analytic_logarithm_existence (A : ValuationSubring ℂ) : ∃ f : ℂ → Additive A.ValueGroupˣ,
    (∀ x ≠ 0, ∀ y ≠ 0, f (x * y) = f x + f y ∧ (f x ≤ f y ↔ x / y ∈ A)) ∧ ∀ x ≠ 0, ∀ k : ℕ, f (x ^ k) = k • f x := by
  classical
  refine ⟨fun x => if o : x = 0 then 0 else .ofMul (.mk0 (A.valuation x) (A.valuation.ne_zero_iff.2 o)),
    fun x x₀ y y₀ => ⟨?_, ?_⟩, fun x x₀ k => ?_⟩
  · simp only [x₀, y₀, mul_ne_zero x₀ y₀, dite_false]
    exact Units.ext (map_mul _ _ _)
  · simp only [x₀, y₀, dite_false]
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (A.valuation.ne_zero_iff.2 y₀))]
    rfl
  · simp only [x₀, pow_ne_zero k x₀, dite_false]
    exact Units.ext (map_pow _ _ _)

variable (b : integrality_condition_matrix_quadratic_forms_2 r W κ A.toSubring) (hW : symmetric_positive_definite_imaginary W) (hr : 2 ≤ r)
include b hW hr

theorem integrality_condition_matrix_quadratic_forms_2.matrix_quadratic_forms (z) :
    ∃ l, is_denominator A.toSubring (scaled_lattice_function_definition W κ (r ^ 2) z) (scaled_lattice_function_definition W κ (r ^ 2) z l) := by
  have r₀ := NeZero.mk (show r ^ 2 ≠ 0 by positivity)
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : extended_index_type_sieve_bilinear_intersection_axioms (Fin h) (r ^ 2) => A.valuation (scaled_lattice_function_definition W κ (r ^ 2) z (up c))
  choose u hu d hd using b.shift_factorization hW r₀.out
  have c₀ : scaled_lattice_function_definition W κ (r ^ 2) z (up c) ≠ 0 := fun o => (b.base_fibre_nonzero hW hr z).elim fun l ne =>
    right_ne_zero_of_mul ((hd l z).symm.trans_ne ne) (by simpa [o] using hc (d l))
  refine ⟨up c, c₀, fun l => ?_, up c, c₀, (div_self c₀).symm ▸ one_mem _⟩
  rw [hd, mul_div_assoc]
  refine mul_mem (hu l) ((A.valuation_le_one_iff _).1 ?_)
  rw [map_div₀]
  exact div_le_one_of_le₀ (hc _) zero_le

theorem WittVectorPair.nonvanishing_divisibility (p : WittVectorPair n W v w) (n₀ : n ≠ 0) (m₀ : m ≠ 0) (hm : n + m = r ^ j)
    (fix : v z = z) (hz : is_denominator A.toSubring (scaled_lattice_function_definition W κ (r ^ 2) z) ν) :
    ∃ l, scaled_lattice_function_definition W κ (r ^ 2) ((n + m) • z - 2 • w z) l ≠ 0 ∧
      ν ^ (r ^ j) ^ 2 / (scaled_lattice_function_definition W κ (r ^ 2) ((n + m) • z - 2 • w z) l * ν ^ (4 * m)) ∈ A := by
  have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  have r₀ : r ≠ 0 := by omega
  choose l hl using b.matrix_quadratic_forms hW hr
  obtain ⟨r_log_bound, two, pow⟩ := analytic_logarithm_existence A
  obtain ⟨f, hf⟩ : ∃ f : V (Fin h) → _, ∀ {z ν}, is_denominator A.toSubring (scaled_lattice_function_definition W κ (r ^ 2) z) ν →
      r_log_bound ν = f z := ⟨_, fun {z ν} k => le_antisymm ((two _ k.1 _ (hl z).1).2.2 (k.integrality (hl z).2.1))
        ((two _ (hl z).1 _ k.1).2.2 (k.2.1 _))⟩
  have le {x y z ξ η ν} (a : is_denominator A.toSubring (scaled_lattice_function_definition W κ (r ^ 2) x) ξ)
      (b : is_denominator A.toSubring (scaled_lattice_function_definition W κ (r ^ 2) y) η)
      (c : is_denominator A.toSubring (scaled_lattice_function_definition W κ (r ^ 2) z) ν) (i k : ℕ) :
      (ξ * η ^ i / ν ^ k ∈ A ↔ f x + i • f y ≤ k • f z) ∧ (ν ^ k / (ξ * η ^ i) ∈ A ↔ k • f z ≤ f x + i • f y) := by
    rw [← hf a, ← hf b, ← hf c, ← pow _ b.1, ← pow _ c.1, ← (two _ a.1 _ (pow_ne_zero i b.1)).1]
    exact ⟨(two _ (mul_ne_zero a.1 (pow_ne_zero i b.1)) _ (pow_ne_zero k c.1)).2.symm,
      (two _ (pow_ne_zero k c.1) _ (mul_ne_zero a.1 (pow_ne_zero i b.1))).2.symm⟩
  have law (x y) : f (x + y) + f (x - y) = 2 • f x + 2 • f y := by
    obtain ⟨ξ, η, p, q, e⟩ := b.existence_scaled_norms_product hW hr (hl x) (hl y)
    rw [← hf p, ← hf q, ← (two _ p.1 _ q.1).1, e, (two _ (pow_ne_zero 2 (hl x).1) _ (pow_ne_zero 2 (hl y).1)).1,
      pow _ (hl x).1, pow _ (hl y).1, hf (hl x), hf (hl y)]
  have key {v w} (p : WittVectorPair n W v w) (x) :
      n • f ((n + m) • x - 2 • w (v x)) + (4 * m) • f (w (v x)) = (n * (n + m) ^ 2) • f x := by
    refine quadratic_func_weighted_identity law (β := (w ∘ₗ v).toAddMonoidHom) n₀ (fun x => p.symm.square _) (fun x => ?_) rfl x
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (Nat.lt_pow_self hr (n := n)).le 2)
    have := p.integrality (m := 0) hW b hr ((zero_matrix_quadratic_forms.shifted_matrix_quadratic_forms hW b r₀ 1 (l x)).pow c)
      (parity_of_n_plus_c_equals_r_j hc.symm) hc.symm (by simp) (hl x) (l (n • x - 2 • w (v x)))
    simp only [Pi.pow_apply, LinearMap.zero_apply, smul_zero, sub_zero, one_smul] at this
    exact le_of_add_le_add_right (((le (hl _) (hl x) (hl x) _ _).1.1 this).trans_eq (by rw [hc, add_nsmul]))
  have sq : (n + m) ^ 2 + 0 = (r ^ j) ^ 2 := by rw [hm, add_zero]
  have low := p.symm.integrality hW b hr ((p.right.squared_matrix_quadratic_forms hW b r₀ (l (w z))).pow (2 * m))
    (by simpa using parity_of_n_plus_c_equals_r_j sq) sq (fun a a' => by simp; ring) hz (l ((n + m) • z - 2 • v (w z)))
  rw [Pi.pow_apply, ← pow_mul, ← mul_assoc, ← hm] at low
  replace low := nsmul_le_nsmul_right ((le (hl _) (hl (w z)) hz _ _).1.1 low) n
  have scale : f (v (w z)) = n • n • f z := by
    have zero : f 0 = 0 := by simpa using quadratic_func_expansion law 0 0 z z
    simpa [show v (w z) = n • z by simpa only [fix] using p.square z, sq, ← mul_nsmul', ← natCast_zsmul, pow_two,
      mul_zsmul] using quadratic_func_expansion law n 0 z z
  rw [← mul_nsmul', ← key p.symm z, nsmul_add, add_le_add_iff_left, scale, smul_comm] at low
  replace low := le_of_nsmul_le_nsmul_right n₀ (le_of_nsmul_le_nsmul_right (n := 4 * m) (by omega) low)
  refine ⟨l _, (hl _).1, (le (hl _) hz hz _ _).2.2 (le_of_nsmul_le_nsmul_right n₀ ?_)⟩
  rw [← hm, ← mul_nsmul', ← key p z, fix, nsmul_add, smul_comm n (4 * m)]
  exact add_le_add_right (nsmul_le_nsmul_right low _) _

end matrix_quadratic_forms_2
