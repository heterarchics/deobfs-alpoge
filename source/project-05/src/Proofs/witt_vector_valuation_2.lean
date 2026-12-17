import Proofs.local_ring_divisibility
import Proofs.symplectic_pairing_kernel

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {h j m n r t : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν : ℂ} {R : Subring ℂ}
    {z : phase_space_pair (Fin h)}
  {v w : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin h)} {A : ValuationSubring ℂ}

theorem is_denominator.local_ring_divisibility {ι : Type} {x : ι → ℂ} {ν' : ℂ} (p : is_denominator R x ν) (q : ∀ i,
    x i / ν' ∈ R) :
    ν / ν' ∈ R :=
  have ⟨_, _, i, i₀, k⟩ := p
  div_mul_div_cancel₀ i₀ ▸ R.mul_mem k (q i)

variable (W v w n) in
structure witt_vector_structure_matrix_quadratic_forms : Prop where
  left : complex_integral_structure W v
  right : complex_integral_structure W w
  adjoint : ∀ a c, symplectic_form_gaussian_sum_identities (w a) c = symplectic_form_gaussian_sum_identities a (v c)
  square : ∀ a, v (w (v a)) = n • v a

namespace witt_vector_structure_matrix_quadratic_forms

theorem symm (p : witt_vector_structure_matrix_quadratic_forms n W v w) : witt_vector_structure_matrix_quadratic_forms n W w v := by
  have adj (a c) : symplectic_form_gaussian_sum_identities (v a) c = symplectic_form_gaussian_sum_identities a (w c) := by
    rw [bilinear_antisymmetric, ← p.adjoint, ← bilinear_antisymmetric]
  refine ⟨p.right, p.left, adj, fun a => bilinear_form_injective fun c => ?_⟩
  rw [p.adjoint, adj, p.adjoint, p.square, pairing_smul_left_matrix_quadratic_forms, pairing_smul_right_matrix_quadratic_forms_2,
    p.adjoint]

theorem witt_vector_bilinear_identity (p : witt_vector_structure_matrix_quadratic_forms n W v w) (m : ℕ) (a c) :
    symplectic_form_gaussian_sum_identities ((n + m) • a - 2 • w (v a)) ((n + m) • c - 2 • w (v c)) + 4 * m * symplectic_form_gaussian_sum_identities
      (v a) (v c) = (n + m) ^ 2 * symplectic_form_gaussian_sum_identities a c := by
  have sub (a b c : phase_space_pair (Fin h)) :
    symplectic_form_gaussian_sum_identities (a - b) c = symplectic_form_gaussian_sum_identities a c - symplectic_form_gaussian_sum_identities b c ∧
    symplectic_form_gaussian_sum_identities c (a - b) = symplectic_form_gaussian_sum_identities c a - symplectic_form_gaussian_sum_identities c b := by
    constructor <;> simp [symplectic_form_gaussian_sum_identities] <;> ring
  simp only [sub, pairing_smul_left_matrix_quadratic_forms, pairing_smul_right_matrix_quadratic_forms_2, p.adjoint, p.square,
    ← p.symm.adjoint a]
  push_cast
  ring

theorem local_ring_divisibility [IsLocalRing R] (p : witt_vector_structure_matrix_quadratic_forms n W v w) (hW : valid_kahler_potential W)
    (b : integrality_condition_matrix_quadratic_forms_3 r W κ R) (hr : 2 ≤ r) {B G}
    (hG : modular_form_data W R r t B G) {c : ℕ} (ht : Even (r * (n + m) + t + r)) (hc : (n + m) ^ 2 + c =
      (r ^ j) ^ 2)
    (hB : ∀ a a', B a a' = 4 * m * symplectic_form_gaussian_sum_identities (v a) (v a') + c * symplectic_form_gaussian_sum_identities a a')
    (hz : is_denominator R (theta_function_scaled W κ (r ^ 2) z) ν) (l) :
    theta_function_scaled W κ (r ^ 2) ((n + m) • z - 2 • w (v z)) l * G z / ν ^ (r ^ j) ^ 2 ∈ R :=
  (((p.right.comp p.left).shifted_theta_product hW b (by omega) (n + m) l).mul hG).local_ring_divisibility hW b hr ht
    (fun a a' => by
    rw [Pi.add_apply, Pi.add_apply, hB, ← add_assoc, ← hc]
    exact (congrArg (· + _) (p.witt_vector_bilinear_identity m a a')).trans (by push_cast; ring)) hz

end witt_vector_structure_matrix_quadratic_forms

theorem parity_of_perfect_square_offset {c : ℕ} (e : n ^ 2 + c = (r ^ j) ^ 2) : Even (r * n + c * (r * 1) + r) := by
  rw [show r * n + c * (r * 1) + r = r * (n + c + 1) by ring, Nat.even_mul, or_iff_not_imp_left,
    Nat.not_even_iff_odd, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add,
      ← Nat.odd_pow_iff two_ne_zero (n := n),
    ← Nat.odd_add, e]
  exact fun o => o.pow.pow

theorem valuation_to_additive_homomorphism (A : ValuationSubring ℂ) : ∃ f : ℂ → Additive A.ValueGroupˣ,
    (∀ x ≠ 0, ∀ y ≠ 0, f (x * y) = f x + f y ∧ (f x ≤ f y ↔ x / y ∈ A)) ∧ ∀ x ≠ 0, ∀ k : ℕ,
      f (x ^ k) = k • f x := by
  classical
  refine ⟨fun x =>
    if o : x = 0 then 0 else .ofMul (.mk0 (A.valuation x) (A.valuation.ne_zero_iff.2 o)),
    fun x x₀ y y₀ => ⟨?_, ?_⟩, fun x x₀ k => ?_⟩
  · simp only [x₀, y₀, mul_ne_zero x₀ y₀, dite_false]
    exact Units.ext (map_mul _ _ _)
  · simp only [x₀, y₀, dite_false]
    rw [← A.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (A.valuation.ne_zero_iff.2 y₀))]
    rfl
  · simp only [x₀, pow_ne_zero k x₀, dite_false]
    exact Units.ext (map_pow _ _ _)

variable (b : integrality_condition_matrix_quadratic_forms_3 r W κ A.toSubring) (hW : valid_kahler_potential W) (hr : 2 ≤ r)
include b hW hr

theorem integrality_condition_matrix_quadratic_forms_3.exists_base_change_polynomial (z) :
    ∃ l, is_denominator A.toSubring (theta_function_scaled W κ (r ^ 2) z) (theta_function_scaled W κ
      (r ^ 2) z l) := by
  have r₀ := NeZero.mk (show r ^ 2 ≠ 0 by positivity)
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : pair_of_fin_functions (Fin h) (r ^ 2) =>
    A.valuation (theta_function_scaled W κ (r ^ 2) z (pair_nat_to_int_cast c))
  choose u hu d hd using b.factor_out_exact_order hW r₀.out
  have c₀ : theta_function_scaled W κ (r ^ 2) z (pair_nat_to_int_cast c) ≠ 0 :=
    fun o => (b.nonvanishing_under_bound hW hr z).elim fun l ne =>
    right_ne_zero_of_mul ((hd l z).symm.trans_ne ne) (by simpa [o] using hc (d l))
  refine ⟨pair_nat_to_int_cast c, c₀, fun l => ?_, pair_nat_to_int_cast c, c₀, (div_self c₀).symm ▸ one_mem _⟩
  rw [hd, mul_div_assoc]
  refine mul_mem (hu l) ((A.valuation_le_one_iff _).1 ?_)
  rw [map_div₀]
  exact div_le_one_of_le₀ (hc _) zero_le

theorem witt_vector_structure_matrix_quadratic_forms.local_ring_unit_component_inverse (p : witt_vector_structure_matrix_quadratic_forms n W v w) (n₀ : n ≠ 0) (m₀ : m ≠ 0)
    (hm : n + m = r ^ j)
    (fix : v z = z) (hz : is_denominator A.toSubring (theta_function_scaled W κ (r ^ 2) z) ν) :
    ∃ l, theta_function_scaled W κ (r ^ 2) ((n + m) • z - 2 • w z) l ≠ 0 ∧
      ν ^ (r ^ j) ^ 2 / (theta_function_scaled W κ (r ^ 2) ((n + m) • z - 2 • w z) l * ν ^ (4 * m)) ∈
        A := by
  have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
  have r₀ : r ≠ 0 := by omega
  choose l hl using b.exists_base_change_polynomial hW hr
  obtain ⟨log_cubed_bound, two, pow⟩ := valuation_to_additive_homomorphism A
  obtain ⟨f, hf⟩ :
    ∃ f : phase_space_pair (Fin h) → _, ∀ {z ν}, is_denominator A.toSubring (theta_function_scaled W κ (r ^ 2) z) ν →
      log_cubed_bound ν = f z :=
        ⟨_, fun {z ν} k => le_antisymm ((two _ k.1 _ (hl z).1).2.2 (k.local_ring_divisibility (hl z).2.1))
        ((two _ (hl z).1 _ k.1).2.2 (k.2.1 _))⟩
  have le {x y z ξ η ν} (a : is_denominator A.toSubring (theta_function_scaled W κ (r ^ 2) x) ξ)
      (b : is_denominator A.toSubring (theta_function_scaled W κ (r ^ 2) y) η)
      (c : is_denominator A.toSubring (theta_function_scaled W κ (r ^ 2) z) ν) (i k : ℕ) :
      (ξ * η ^ i / ν ^ k ∈ A ↔ f x + i • f y ≤ k • f z) ∧ (ν ^ k / (ξ * η ^ i) ∈ A ↔
        k • f z ≤ f x + i • f y) := by
    rw [← hf a, ← hf b, ← hf c, ← pow _ b.1, ← pow _ c.1, ← (two _ a.1 _ (pow_ne_zero i b.1)).1]
    exact ⟨(two _ (mul_ne_zero a.1 (pow_ne_zero i b.1)) _ (pow_ne_zero k c.1)).2.symm,
      (two _ (pow_ne_zero k c.1) _ (mul_ne_zero a.1 (pow_ne_zero i b.1))).2.symm⟩
  have law (x y) : f (x + y) + f (x - y) = 2 • f x + 2 • f y := by
    obtain ⟨ξ, η, p, q, e⟩ := b.valuation_product_rule_for_sum_and_diff hW hr (hl x) (hl y)
    rw [← hf p, ← hf q, ← (two _ p.1 _ q.1).1, e,
      (two _ (pow_ne_zero 2 (hl x).1) _ (pow_ne_zero 2 (hl y).1)).1,
      pow _ (hl x).1, pow _ (hl y).1, hf (hl x), hf (hl y)]
  have key {v w} (p : witt_vector_structure_matrix_quadratic_forms n W v w) (x) :
      n • f ((n + m) • x - 2 • w (v x)) + (4 * m) • f (w (v x)) = (n * (n + m) ^ 2) • f x := by
    refine jensen_weighted_identity law (β := (w ∘ₗ v).toAddMonoidHom) n₀ (fun x =>
      p.symm.square _) (fun x => ?_) rfl x
    obtain ⟨c, hc⟩ :=
      Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (Nat.lt_pow_self hr (n := n)).le 2)
    have := p.local_ring_divisibility (m := 0) hW b hr ((zero_map_is_complex_integral.shifted_theta_product hW b r₀ 1 (l x)).pow c)
      (parity_of_perfect_square_offset hc.symm) hc.symm (by simp) (hl x) (l (n • x - 2 • w (v x)))
    simp only [Pi.pow_apply, LinearMap.zero_apply, smul_zero, sub_zero, one_smul] at this
    exact le_of_add_le_add_right (((le (hl _) (hl x) (hl x) _ _).1.1 this).trans_eq (by
      rw [hc, add_nsmul]))
  have sq : (n + m) ^ 2 + 0 = (r ^ j) ^ 2 := by rw [hm, add_zero]
  have low := p.symm.local_ring_divisibility hW b hr ((p.right.squared_theta hW b r₀ (l (w z))).pow (2 * m))
    (by simpa using parity_of_perfect_square_offset sq) sq (fun a a' => by
      simp; ring) hz (l ((n + m) • z - 2 • v (w z)))
  rw [Pi.pow_apply, ← pow_mul, ← mul_assoc, ← hm] at low
  replace low := nsmul_le_nsmul_right ((le (hl _) (hl (w z)) hz _ _).1.1 low) n
  have scale : f (v (w z)) = n • n • f z := by
    have zero : f 0 = 0 := by simpa using jensen_quadratic_expansion law 0 0 z z
    simpa [show v (w z) = n • z by
      simpa only [fix] using p.square z, sq, ← mul_nsmul', ← natCast_zsmul, pow_two,
      mul_zsmul] using jensen_quadratic_expansion law n 0 z z
  rw [← mul_nsmul', ← key p.symm z, nsmul_add, add_le_add_iff_left, scale, smul_comm] at low
  replace low := le_of_nsmul_le_nsmul_right n₀ (le_of_nsmul_le_nsmul_right (n := 4 * m) (by
    omega) low)
  refine ⟨l _, (hl _).1, (le (hl _) hz hz _ _).2.2 (le_of_nsmul_le_nsmul_right n₀ ?_)⟩
  rw [← hm, ← mul_nsmul', ← key p z, fix, nsmul_add, smul_comm n (4 * m)]
  exact add_le_add_right (nsmul_le_nsmul_right low _) _

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g h k n q r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν μ : ℂ} {R₀ R : Subring ℂ}
    {Γ : Subgroup (RingAut ℂ)}
  {X : abelian_scheme_data g k Γ} {N Q' : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin h)}
    {Q : phase_space_pair (Fin h) →ₗ[ℝ] phase_space_pair (Fin g)} {a : phase_space_pair (Fin g)}

theorem is_denominator.mono {ι : Type} {x : ι → ℂ} (p : is_denominator R₀ x ν) (le : R₀ ≤ R) :
    is_denominator R x ν :=
  ⟨p.1, fun i => le (p.2.1 i), p.2.2.imp fun _ k => ⟨k.1, le k.2⟩⟩

theorem abelian_scheme_data.polarization_data_matrix_quadratic_forms.local_ring_divisibility [IsLocalRing R] (e : X.polarization_data_matrix_quadratic_forms W N Q' Q q n)
    (b : integrality_condition_matrix_quadratic_forms_3 r W κ R)
    (hr : 2 ≤ r) {d : ℕ} {F : phase_space_pair (Fin g) →
      ℂ} (hF : is_modular_form_condition X.Ω X.lattice (r ^ 4 * q * (4 * d)) F)
    (int : X.minimal_at_v r R F) (ha : is_denominator R (theta_function_scaled W κ (r ^ 2) (N (r ^ 2 • a))) ν) :
    F a / ν ^ (4 * d) ∈ R := by
  have r₀ : r ≠ 0 := by omega
  obtain ⟨A, le, dom⟩ := local_ring_valuation_subring R
  obtain ⟨left, w, right, adj, n, n₀, sq⟩ := e.exists_adjoint_wrt_form
  have p : witt_vector_structure_matrix_quadratic_forms n W (N ∘ₗ Q) w := ⟨left, right, adj, fun _ => sq _⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hr (n := n + d))
  have hm : n + (d + (c + 1)) = r ^ (n + d) := by omega
  have fix : (N ∘ₗ Q) (N (r ^ 2 • a)) = N (r ^ 2 • a) := congrArg N (e.retract _)
  obtain ⟨l, l₀, inv⟩ := p.local_ring_unit_component_inverse (b.mono le) e.symmetric_implies hr n₀ (by omega) hm fix (ha.mono le)
  obtain ⟨w_measure, -, i, i₀, hi⟩ := id ha
  have sq : (n + (d + (c + 1))) ^ 2 + 0 = (r ^ (n + d)) ^ 2 := by rw [hm, add_zero]
  have form := left.squared_theta e.symmetric_implies b r₀ i
  have one := p.local_ring_divisibility e.symmetric_implies b hr (form.pow (2 * (d + (c + 1)))) (by
    simpa using parity_of_perfect_square_offset sq) sq
    (fun _ _ => by simp; ring) ha l
  have two := p.local_ring_divisibility e.symmetric_implies b hr ((form.pow (2 * (c + 1))).mul (e.from_lattice_integrality r₀ hF int))
    (by simpa using parity_of_perfect_square_offset sq) sq (fun _ _ => by simp; ring) ha l
  simp only [Pi.mul_apply, Pi.pow_apply, fix, e.retract] at one two
  rw [← Nat.cast_smul_eq_nsmul ℝ (r ^ 2) a, inv_smul_smul₀ (by
    positivity), Nat.cast_smul_eq_nsmul] at two
  generalize theta_function_scaled W κ (r ^ 2) (_ - _) l = y at l₀ inv one two
  generalize theta_function_scaled W κ (r ^ 2) _ i = x at i₀ hi one two
  have s₀ := pow_ne_zero ((r ^ (n + d)) ^ 2) w_measure
  generalize ν ^ (r ^ (n + d)) ^ 2 = s at s₀ inv one two
  have unit := dom (y * ν ^ (4 * (d + (c + 1))) / s) (by
    convert R.mul_mem one (R.pow_mem hi (4 * (d + (c + 1)))) using 1
    rw [div_pow]
    field_simp
    ring) (inv_div _ s ▸ inv)
  convert R.mul_mem (R.mul_mem two (R.pow_mem hi (4 * (c + 1)))) unit using 1
  rw [div_pow]
  field_simp
  ring

theorem holds_for_r_ge_2 (hr : 2 ≤ r) : integrality_main_property r := by
  intro g h k Γ X W N Q' Q q n κ R₀ R _ m ψ e b le basis
  obtain ⟨d, hd⟩ : ∃ d, 4 * (64 * q) = d + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by have := e.ne_zero; omega)).symm⟩
  have deg : (16 * r ^ 2 * q) ^ 2 = r ^ 4 * q * (4 * (64 * q)) := by ring
  rw [deg] at basis ⊢
  let y (a) := theta_function_scaled W κ (r ^ 2) (N (r ^ 2 • a))
  have span (l l') : ∃ c : Fin m → ℂ, (∀ i, c i ∈ R) ∧ ∀ a ν, y a l * y a l' ^ d / ν = ∑ i,
    c i * (ψ i a / ν) := by
    obtain ⟨form, int⟩ := e.scaled_kernel_condition b (by omega) l l' (d := d) ⟨128 * q - 1, by omega⟩ rfl
    obtain ⟨c, hc, mem⟩ := basis.y_bound_implies_integral _ (hd ▸ form)
    refine ⟨c, fun i => le (mem int i), fun a ν => (congrArg (· / ν) (congrFun hc a)).trans ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have bound {S : Subring ℂ} [IsLocalRing S] (le : R₀ ≤ S) {a ν} (p : is_denominator S (y a) ν) (i) :
      ψ i a / ν ^ (d + 1) ∈ S :=
        hd ▸ e.local_ring_divisibility (b.mono le) hr (basis.form i) (fun j x o => le (basis.integral i j x o)) p
  have down {a μ} (p : is_denominator R (ψ · a) μ) : ∃ ν, is_denominator R (y a) ν ∧ ν ^ (d + 1) / μ ∈ R := by
    obtain ⟨A, le', dom⟩ := local_ring_valuation_subring R
    have : IsLocalRing A.toSubring := inferInstanceAs (IsLocalRing A)
    obtain ⟨l, hl⟩ := (b.mono (le.trans le')).exists_base_change_polynomial e.symmetric_implies hr (N (r ^ 2 • a))
    have mem (l') : y a l' * y a l ^ d / μ ∈ R := (span l' l).elim fun c k =>
      k.2 a μ ▸ sum_mem fun i _ => mul_mem (k.1 i) (p.2.1 i)
    have top : y a l ^ (d + 1) / μ ∈ R := pow_succ' (y a l) d ▸ mem l
    have l₀ : y a l ≠ 0 := hl.1
    refine ⟨_, ⟨l₀, fun l' => ?_, l, l₀, (div_self l₀).symm ▸ one_mem _⟩, top⟩
    convert R.mul_mem (mem l') (dom _ top (inv_div _ μ ▸ (p.mono le').local_ring_divisibility
      (bound (le.trans le') hl))) using 1
    have := p.1
    field_simp
    ring
  intro a μ p
  obtain ⟨ν, hν, top⟩ := down p
  refine ⟨fun a' μ' p' => ?_, fun s F hF int => ?_⟩
  · obtain ⟨ν', hν', -⟩ := down p'
    obtain ⟨-, ξ, -, k, -⟩ := (b.mono le).valuation_product_rule_for_sum_and_diff e.symmetric_implies hr hν hν'
    rw [← map_sub, ← smul_sub] at k
    obtain ⟨poly_family, -, l, l₀, hl⟩ := id k
    obtain ⟨c, hc, sum⟩ := span l l
    obtain ⟨i, i₀, hi⟩ := local_ring_unit_component_inverse hc (bound le k)
      (sum _ _ ▸ div_ne_zero (mul_ne_zero l₀ (pow_ne_zero _ l₀)) (pow_ne_zero _ poly_family))
      (by rw [← sum, ← pow_succ', inv_div, ← div_pow]; exact pow_mem hl _)
    exact ⟨_, pow_ne_zero _ poly_family, bound le k, i, (div_ne_zero_iff.1 i₀).1,
      inv_div _ (ξ ^ (d + 1)) ▸ hi⟩
  · convert R.mul_mem (e.local_ring_divisibility (b.mono le) hr (d := 64 * q * s) (by convert hF using 1; ring)
      (fun j x o => le (int j x o)) hν) (R.pow_mem top s) using 1
    rw [div_pow, ← pow_mul, ← hd, mul_assoc 4, div_mul_div_cancel₀ (pow_ne_zero _ hν.1)]

end matrix_quadratic_forms

end
