import Mathlib.Topology.UniformSpace.Uniformizable
import Proofs.integer_lattice_symplectic

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}
section

theorem finite_product_summable_fubini {Z : Type} (R : ℕ) (f : Fin R → Z → ℂ) (h : ∀ i, Summable fun l =>
    ‖f i l‖) :
    (Summable fun L : Fin R → Z => ‖∏ i, f i (L i)‖) ∧
      ∑' L : Fin R → Z, ∏ i, f i (L i) = ∏ i, ∑' l, f i l := by
  induction R with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ R ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    have e : ∀ t : Z × (Fin R → Z), ∏ i, f i (Fin.consEquiv (fun _ => Z) t i) =
        f 0 t.1 * ∏ i : Fin R, f i.succ (t.2 i) := fun t => Fin.prod_univ_succ _
    constructor
    · refine (Fin.consEquiv fun _ => Z).summable_iff.1 ?_
      simp only [Function.comp_def, e]
      exact Summable.mul_norm (f := f 0) (g := fun L : Fin R → Z => ∏ i : Fin R, f i.succ (L i))
        (h 0) a
    · rw [← (Fin.consEquiv fun _ => Z).tsum_eq, Fin.prod_univ_succ, ← b]
      simp only [e]
      exact (tsum_mul_tsum_of_summable_norm (f := f 0)
        (g := fun L : Fin R → Z => ∏ i : Fin R, f i.succ (L i)) (h 0) a).symm

def quadratic_form_expression_gaussian_sum_identities (Ω : Matrix n n ℂ) (m y x : n → ℂ) : ℂ := m ⬝ᵥ Ω *ᵥ m + 2 * m ⬝ᵥ y - x ⬝ᵥ y

theorem gaussian_sum_product_identity (h : valid_kahler_potential Ω) {R : ℕ} (a : Fin R → rational_pair_type n) :
    HasSum (fun L : Fin R → n → ℤ =>
    complex_exponential_factor (∑ i, quadratic_form_expression_gaussian_sum_identities Ω ((fun j => (L i j : ℂ)) + fun j => ((a i).1 j : ℂ)) (fun j =>
      (a i).2 j)
      fun j => (a i).1 j)) (∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i))) := by
  obtain ⟨c, c0, hc⟩ := posdef_l1_squared_bound h.2
  obtain ⟨s, e⟩ :=
    finite_product_summable_fubini R (fun i (l : n → ℤ) =>
    complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities (cast_rat_to_real_pair (a i)).1 ⬝ᵥ shifted_momentum Ω (cast_rat_to_real_pair (a i))) *
    complex_exponential_factor ((fun j => (l j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (l j : ℂ)) + 2 • shifted_momentum Ω
      (cast_rat_to_real_pair (a i))))) fun i => by
      simp only [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (gaussian_sum_coefficient_bound_gaussian_sum_identities (half_pos c0)
        (fun x => by simpa [mul_div_cancel₀] using hc x) (fun i j => by
          simpa using (half_pos c0).le)
        fun j => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ j))
        (summable_exp_neg_abs_sum.mul_left _)).mul_left _
  simp only [tsum_mul_left] at e
  have := s.of_norm.hasSum
  rw [e] at this
  refine this.congr_fun fun L => ?_
  rw [complex_exp_sum_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← is_additive_to_multiplicative]
  congr 1
  have e1 : embed_real_to_complex_gaussian_sum_identities (cast_rat_to_real_pair (a i)).1 = fun j => ((a i).1 j : ℂ) := by
    funext j; simp [embed_real_to_complex_gaussian_sum_identities, cast_rat_to_real_pair]
  have e2 : embed_real_to_complex_gaussian_sum_identities (cast_rat_to_real_pair (a i)).2 = fun j => ((a i).2 j : ℂ) := by
    funext j; simp [embed_real_to_complex_gaussian_sum_identities, cast_rat_to_real_pair]
  rw [quadratic_form_expression_gaussian_sum_identities, shifted_momentum, e1, e2]
  generalize (fun j => ((a i).1 j : ℂ)) = x
  generalize (fun j => ((a i).2 j : ℂ)) = y
  generalize (fun j => (L i j : ℂ)) = l
  have : x ⬝ᵥ Ω *ᵥ l = l ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, two_smul, this]
  ring

omit [DecidableEq n] in
theorem centered_bilinear_form_identity {r : ℕ} (hr : r ≠ 0) (M : (n → ℂ) →ₗ[ℂ] n →
    ℂ) (u v : Fin (2 * r) → n → ℂ) :
    ∑ i, (u i - (r : ℂ)⁻¹ • ∑ j, u j) ⬝ᵥ M (v i - (r : ℂ)⁻¹ • ∑ j, v j) = ∑ i, u i ⬝ᵥ M (v i) := by
  have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  simp only [map_sub, map_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    Finset.sum_sub_distrib, smul_eq_mul, ← Finset.mul_sum, Finset.sum_const]
  simp only [← sum_dotProduct, ← dotProduct_sum, ← map_sum, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [DecidableEq n] in
theorem centered_quadratic_form_identity {r : ℕ} (hr : r ≠ 0) (m y x : Fin (2 * r) → n → ℂ) :
    ∑ i, quadratic_form_expression_gaussian_sum_identities Ω (m i - (r : ℂ)⁻¹ • ∑ j, m j) (y i - (r : ℂ)⁻¹ • ∑ j, y j)
      (x i - (r : ℂ)⁻¹ • ∑ j, x j) = ∑ i, quadratic_form_expression_gaussian_sum_identities Ω (m i) (y i) (x i) := by
  simp only [quadratic_form_expression_gaussian_sum_identities, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact congrArg₂ _ (congrArg₂ _ (centered_bilinear_form_identity hr Ω.mulVecLin m m)
    (congrArg _ (centered_bilinear_form_identity hr .id m y)))
    (centered_bilinear_form_identity hr .id x y)

theorem root_of_unity_sum_divisibility {r : ℕ} (hr : r ≠ 0) (w : n → ℤ) :
    ∑ b : n → Fin r, complex_exponential_factor (∑ j, 2 * (w j : ℂ) / r * (b j : ℕ)) =
      if ∀ j, (r : ℤ) ∣ w j then (r : ℂ) ^ Fintype.card n else 0 := by
  have poly_f : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have power_2 : ∀ (t : ℂ) (k : ℕ), complex_exponential_factor (t * k) = complex_exponential_factor t ^ k := fun t k => by
    rw [complex_exponential_factor, complex_exponential_factor, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [complex_exp_sum_eq_prod, power_2]
  rw [← Fintype.prod_sum fun j (k : Fin r) => complex_exponential_factor (2 * (w j : ℂ) / r) ^ (k : ℕ)]
  split_ifs with H
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨u, hu⟩ := H j
    rw [hu, show 2 * ((r * u : ℤ) : ℂ) / r = 2 * u by push_cast; field_simp, complex_exp_even_integer]
    simp
  · obtain ⟨j, hj⟩ := not_forall.1 H
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => complex_exponential_factor (2 * (w j : ℂ) / r) ^ k), geom_sum_eq, ← power_2,
      div_mul_cancel₀ _ poly_f, complex_exp_even_integer, sub_self, zero_div]
    intro e
    obtain ⟨u, hu⟩ := Complex.exp_eq_one_iff.1 e
    refine hj ⟨u, Int.cast_injective (α := ℂ) ?_⟩
    have p0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp at hu
    linear_combination hu

end

theorem theta_function_satisfies_condition (h : valid_kahler_potential Ω) {r : ℕ} (hr : r ≠ 0) :
    weil_representation_structure r (fun t => complex_exponential_factor t) fun a => gauss_sum_shifted Ω (cast_rat_to_real_pair a) := by
  have := NeZero.mk hr
  have poly_f : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  refine ⟨fun s t => by rw [Rat.cast_add, is_additive_to_multiplicative], by simpa using complex_exp_integer 1,
    fun a => ?_, fun a l hl => ?_, 0, fun a => ?_⟩
  · rw [← theta_neg_eq]
    congr 1
    ext <;> simp [cast_rat_to_real_pair]
  · choose k₁ h₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.1 i trivial)
    choose k₂ h₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.2 i trivial)
    obtain rfl : l = (fun i => (k₁ i : ℚ), fun i => (k₂ i : ℚ)) := by
      ext i
      · simpa using (h₁ i).symm
      · simpa using (h₂ i).symm
    have := congrFun (h.theta_shift_sign (k₁, k₂)) (cast_rat_to_real_pair a)
    rw [gauss_kernel_twist, ← complex_exp_integer, Pi.smul_apply, smul_eq_mul,
      ← eq_inv_mul_iff_mul_eq₀ (complex_exp_never_zero _),
      ← mul_assoc, complex_exponential_factor, ← Complex.exp_neg, complex_exponential_factor, ← Complex.exp_add] at this
    refine (congrArg _ (by ext <;> simp [cast_rat_to_real_pair, cast_integer_to_real_pair])).trans (this.trans ?_)
    rw [complex_exponential_factor]
    congr 2
    simp [rational_symplectic_form, symplectic_form_gaussian_sum_identities, cast_rat_to_real_pair, cast_integer_to_real_pair, dotProduct, mul_comm]
    ring
  let x : Fin (2 * r) → n → ℂ := fun i j => (a i).1 j
  let y : Fin (2 * r) → n → ℂ := fun i j => (a i).2 j
  let G : (Fin (2 * r) → n → ℂ) → ℂ := fun d => complex_exponential_factor (∑ i, quadratic_form_expression_gaussian_sum_identities Ω (d i + x i) (y i) (x i))
  let c : (n → ℤ) → n → ℂ := fun l j => l j
  have cs : ∀ L : Fin (2 * r) → n → ℤ, c (∑ i, L i) = ∑ i, c (L i) := fun L => by
    funext j
    simp [c]
  have lhs : HasSum (fun L : Fin (2 * r) → n → ℤ => G fun i => c (L i) - (r : ℂ)⁻¹ • ∑ j, c (L j))
      (∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    convert gaussian_sum_product_identity h fun i => a i - (r : ℚ)⁻¹ • ∑ j, a j using 2 with L
    refine congrArg complex_exponential_factor ((centered_quadratic_form_identity hr _ _ _).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    congr 1 <;> funext j <;> simp [x, y, c, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    field_simp
    ring
  have rhs : ∀ b : pair_of_fin_functions n r, HasSum (fun K : Fin (2 * r) → n → ℤ =>
      complex_exponential_factor (∑ j, 2 * ((∑ i, K i j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i j => K i j + (b.1 j : ℕ) / r)
      (complex_exponential_factor ((0 : pair_of_fin_functions n r → ℚ) b + rational_symplectic_form (scale_lattice_point_rat b) (∑ j,
        a j) : ℚ) * ∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i + scale_lattice_point_rat b))) := fun b => by
    refine ((gaussian_sum_product_identity h fun i => a i + scale_lattice_point_rat b).mul_left _).congr_fun fun K =>
      ?_
    rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
    congr 1
    simp only [quadratic_form_expression_gaussian_sum_identities, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have : ∀ i, ((fun j => (K i j : ℂ) + (b.1 j : ℕ) / r) + x i) =
        (fun j => (K i j : ℂ)) + fun j => (((a i + scale_lattice_point_rat b).1 j : ℚ) : ℂ) := fun i => by
      funext j
      simp [x, scale_lattice_point_rat]
      ring
    simp only [this]
    rw [← sub_eq_zero]
    generalize (∑ i : Fin (2 * r), (_ : n → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [dotProduct, Finset.mul_sum,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * r))))]
    simp only [rational_symplectic_form, scale_lattice_point_rat, x, y, dotProduct, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Pi.add_apply,
      Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add]
    push_cast
    suffices e : ∀ A B C D E S T : n → ℂ, (∀ j, A j + B j - C j = S j - T j + D j - E j) →
      ∑ j, A j + (q + ∑ j, B j - ∑ j, C j) - (∑ j, S j - ∑ j, T j + (q + ∑ j, D j - ∑ j,
        E j)) = 0 from
      e _ _ _ _ _ _ _ fun j => by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
    intro A B C D E S T e
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    linear_combination this
  let w : (Fin (2 * r) → n → ℤ) → n → Fin r := fun L j =>
    ⟨((-∑ i, L i j) % r).toNat, by
      have := Int.emod_lt_of_pos (-∑ i, L i j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-∑ i, L i j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  let J : (Fin (2 * r) → n → ℤ) → (n → Fin r) × (Fin (2 * r) → n → ℤ) := fun L =>
    (w L, fun i j => L i j + (-∑ i, L i j) / r)
  have h_sum_identity : ∀ L j, ∑ i, (J L).2 i j + (J L).1 j = r * ((-∑ i, L i j) / r) := fun L j => by
    simp only [J, hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination Int.emod_add_mul_ediv (-∑ i, L i j) r
  have inj : Function.Injective J := fun L L' e => funext₂ fun i j => by
    have a := h_sum_identity L j
    rw [e, h_sum_identity, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
    have := congrFun₂ (congrArg Prod.snd e) i j
    simp only [J] at this
    omega
  let F : (n → Fin r) × (Fin (2 * r) → n → ℤ) → ℂ := fun t => ∑ b : n → Fin r,
    complex_exponential_factor (∑ j, 2 * ((∑ i, t.2 i j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i j => t.2 i j + (t.1 j : ℕ) / r
  have tot : HasSum F (r ^ Fintype.card n * ∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - (r : ℚ)⁻¹ • ∑ j,
    a j))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, root_of_unity_sum_divisibility hr]
      rw [ite_eq_right fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -∑ i, (t.2 i j - u j) = t.1 j + r * u j := fun j => by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i j => t.2 i j - u j, Prod.ext (funext fun j =>
        Fin.ext (Nat.cast_injective (R := ℤ) ?_))
        (funext₂ fun i j => ?_)⟩
      · refine (hw (fun i j => t.2 i j - u j) j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · simp only [J]
        rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add, sub_add_cancel]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, root_of_unity_sum_divisibility hr]
      rw [ite_eq_left fun j => ⟨_, h_sum_identity L j⟩]
      congr 2
      funext i j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-∑ i, L i j) r)
      rw [← hw] at this
      simp only [J, c, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem weil_representation_structure.ultrafilter_limit_map_single {R k k' : Type} [CommRing R] [Field k] [Field k'] {f : R →+* k}
    (hf : Function.Injective f) (g : R →+* k') {r : ℕ} {e : ℚ → R} {θ : rational_pair_type n → R} {c : k}
    (hc : c ≠ 0) (h : weil_representation_structure r (fun t => f (e t)) fun a => c * f (θ a)) :
    weil_representation_structure r (fun t => g (e t)) fun a => g (θ a) := by
  refine ⟨fun s t => ?_, ?_, fun a => ?_, fun a l hl => ?_, h.exists_beta_product_norm_inequality.imp fun d hd a => ?_⟩
  · rw [← map_mul]
    exact congrArg g (hf ((h.add s t).trans (map_mul f _ _).symm))
  · rw [show e 1 = -1 from hf (h.one.trans (by simp)), map_neg, map_one]
  · exact congrArg g (hf (mul_left_cancel₀ hc (h.even a)))
  · rw [← map_mul]
    exact congrArg g (hf (mul_left_cancel₀ hc ((h.almost_everywhere_main_result a l hl).trans (by rw [map_mul]; ring))))
  · have : (r : R) ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
        ∑ b, e (d b + rational_symplectic_form (scale_lattice_point_rat b) (∑ j, a j)) * ∏ i,
          θ (a i + scale_lattice_point_rat b) :=
      hf (mul_left_cancel₀ (pow_ne_zero (2 * r) hc) (by
        have := hd a
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
        simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using this))
    simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using congrArg g this

end multivariate_polynomial_homogeneous.gaussian_sum_identities

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {w : B.X ⟶ B.X}
  {j : phase_space_pair (Fin g) →+ additive_monoid_hom_to_obj B (e.comp (algebraMap M alg_closure_Q))} {σ : RingAut ℂ}

theorem matrix_vec_dot_transpose_identity {k : Type} [CommRing k] (A : Matrix (Fin g) (Fin g) k)
    (u v : Fin g → k) :
    A *ᵥ u ⬝ᵥ v = u ⬝ᵥ Aᵀ *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem shifted_vectors_inner_product_identity {m : ℕ} {r : ℂ} (F : Matrix (Fin g) (Fin g) ℂ)
    (A A' : Fin m → Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ i u v, A i *ᵥ u ⬝ᵥ F *ᵥ v = u ⬝ᵥ F *ᵥ A' i *ᵥ v)
    (h' : ∀ v, ∑ i, A' i *ᵥ A' i *ᵥ v = (2 * r) • v) {u v : Fin m → Fin g → ℂ} {μ η : Fin g → ℂ}
    (hu : r • μ = ∑ i, A i *ᵥ u i) (boolean_component_weight : r • η = ∑ i, A' i *ᵥ v i) :
    ∑ i, (u i - A i *ᵥ μ) ⬝ᵥ F *ᵥ (v i - A' i *ᵥ η) = ∑ i, u i ⬝ᵥ F *ᵥ v i := by
  have e₁ : ∑ i, u i ⬝ᵥ F *ᵥ A' i *ᵥ η = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [← h]
    rw [← sum_dotProduct, ← hu, smul_dotProduct, smul_eq_mul]
  have e₂ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ v i = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, ← boolean_component_weight, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e₃ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ A' i *ᵥ η = 2 * r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, h', mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, e₁, e₂, e₃]
  ring

noncomputable def rat_vec_to_complex_vec : (Fin g → ℚ) →+ Fin g → ℂ :=
  (Rat.castHom ℂ).toAddMonoidHom.compLeft _

def int_vec_to_complex_vec : (Fin g → ℤ) →+ Fin g → ℂ := (Int.castRingHom ℂ).toAddMonoidHom.compLeft _

private theorem rat_vec_to_complex_vec_apply (u : Fin g → ℚ) (i) : rat_vec_to_complex_vec u i = u i := rfl

private theorem int_vec_to_complex_vec_apply (u : Fin g → ℤ) (i) : int_vec_to_complex_vec u i = u i := rfl

theorem rat_cast_commutes_with_int_matrix_vec_mul (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℚ) :
    rat_vec_to_complex_vec (A.map (↑) *ᵥ u) = A.map (↑) *ᵥ rat_vec_to_complex_vec u := by
  funext i
  simp [rat_vec_to_complex_vec_apply, mulVec, dotProduct]

theorem int_cast_commutes_with_int_matrix_vec_mul (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℤ) :
    int_vec_to_complex_vec (A *ᵥ u) = A.map (↑) *ᵥ int_vec_to_complex_vec u := by
  funext i
  simp [int_vec_to_complex_vec_apply, mulVec, dotProduct]

theorem main_product_sum_identity_gaussian_sum_identities (h : valid_kahler_potential Ω) {r m : ℕ} (hr : r ≠ 0) (S : Fin m →
    Matrix (Fin g) (Fin g) ℤ)
    (hS : ∑ i, S i * S i = (2 * r : ℤ) • 1)
    (cond_exp_invariant_under_equivalence : ∀ i, Ω * (S i).map (↑) = (S i)ᵀ.map (↑) * Ω) (a : Fin m →
      rational_pair_type (Fin g)) (τ : rational_pair_type (Fin g))
    (hτ : r • τ = ∑ i, symplectic_matrix_action (S i) (a i)) :
    r ^ Fintype.card (Fin g) * ∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - symplectic_matrix_action (S i) τ)) =
      ∑ b : pair_of_fin_functions (Fin g) r, complex_exponential_factor (rational_symplectic_form (scale_lattice_point_rat b) (r • τ) : ℚ) * ∏ i,
        gauss_sum_shifted Ω (cast_rat_to_real_pair (a i + symplectic_matrix_action (S i) (scale_lattice_point_rat b))) := by
  have := NeZero.mk hr
  have poly_f : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let A : Fin m → Matrix (Fin g) (Fin g) ℂ := fun i => (S i).map (↑)
  have extended_graph_type : ∀ i, (S i)ᵀ.map (↑) = (A i)ᵀ := fun _ => rfl
  have sc_from_ack_two : ∑ i, A i * A i = (2 * r : ℂ) • 1 := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix hS
    rw [map_sum, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ] at this
    simp only [map_mul] at this
    exact_mod_cast this
  have s₁ : ∀ v, ∑ i, A i *ᵥ A i *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, sc_from_ack_two, smul_mulVec, one_mulVec]
  have s₂ : ∀ v, ∑ i, (A i)ᵀ *ᵥ (A i)ᵀ *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec, ← transpose_mul]
    rw [← sum_mulVec, ← transpose_sum, sc_from_ack_two, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
  have s₃ : ∀ v, ∑ i, S i *ᵥ S i *ᵥ v = (2 * r : ℤ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, hS, smul_mulVec, one_mulVec]
  have greedy_orthogonal_outside : ∀ {u y x : Fin m → Fin g → ℂ} {μ η ξ : Fin g → ℂ}, (r : ℂ) • μ = ∑ i, A i *ᵥ u i →
      (r : ℂ) • η = ∑ i, (A i)ᵀ *ᵥ y i → (r : ℂ) • ξ = ∑ i, A i *ᵥ x i →
      ∑ i, quadratic_form_expression_gaussian_sum_identities Ω (u i - A i *ᵥ μ) (y i - (A i)ᵀ *ᵥ η) (x i - A i *ᵥ ξ) =
        ∑ i, quadratic_form_expression_gaussian_sum_identities Ω (u i) (y i) (x i) := fun hu hy hx => by
    have o₁ := shifted_vectors_inner_product_identity Ω A A (fun i u v => by
      rw [matrix_vec_dot_transpose_identity, mulVec_mulVec, mulVec_mulVec, cond_exp_invariant_under_equivalence]; rfl) s₁ hu hu
    have o := fun {u μ} hu => shifted_vectors_inner_product_identity 1 A (fun i => (A i)ᵀ) (fun i u v => by
      rw [matrix_vec_dot_transpose_identity, one_mulVec, one_mulVec]) s₂ (u := u) (μ := μ) hu hy
    simp only [one_mulVec] at o
    simp only [quadratic_form_expression_gaussian_sum_identities, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, o₁,
      o hu, o hx]
  let x : Fin m → Fin g → ℂ := fun i => rat_vec_to_complex_vec (a i).1
  let y : Fin m → Fin g → ℂ := fun i => rat_vec_to_complex_vec (a i).2
  have hx : (r : ℂ) • rat_vec_to_complex_vec τ.1 = ∑ i, A i *ᵥ x i := by
    have := congrArg (fun z => rat_vec_to_complex_vec z.1) hτ
    simpa only [Prod.smul_fst, Prod.fst_sum, map_nsmul, map_sum, symplectic_matrix_action, rat_cast_commutes_with_int_matrix_vec_mul,
      ← Nat.cast_smul_eq_nsmul ℂ] using this
  have hy : (r : ℂ) • rat_vec_to_complex_vec τ.2 = ∑ i, (A i)ᵀ *ᵥ y i := by
    have := congrArg (fun z => rat_vec_to_complex_vec z.2) hτ
    simp only [Prod.smul_snd, Prod.snd_sum, map_nsmul, map_sum, symplectic_matrix_action, rat_cast_commutes_with_int_matrix_vec_mul,
      ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact this
  let G : (Fin m → Fin g → ℂ) → ℂ := fun d => complex_exponential_factor (∑ i, quadratic_form_expression_gaussian_sum_identities Ω (d i + x i) (y i) (x i))
  let W : (Fin m → Fin g → ℤ) → Fin g → ℤ := fun L => ∑ i, S i *ᵥ L i
  have hW : ∀ L, int_vec_to_complex_vec (W L) = ∑ i, A i *ᵥ int_vec_to_complex_vec (L i) := fun L => by
    simp only [W, map_sum, int_cast_commutes_with_int_matrix_vec_mul, A]
  have pt : ∀ a : Fin m → rational_pair_type (Fin g), HasSum (fun L : Fin m → Fin g → ℤ =>
      complex_exponential_factor (∑ i, quadratic_form_expression_gaussian_sum_identities Ω (int_vec_to_complex_vec (L i) + rat_vec_to_complex_vec (a i).1) (rat_vec_to_complex_vec (a i).2)
        (rat_vec_to_complex_vec (a i).1)))
      (∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i))) := gaussian_sum_product_identity h
  have lhs : HasSum (fun L : Fin m → Fin g → ℤ =>
      G fun i => int_vec_to_complex_vec (L i) - A i *ᵥ (r : ℂ)⁻¹ • int_vec_to_complex_vec (W L))
      (∏ i, gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - symplectic_matrix_action (S i) τ))) := by
    refine (pt fun i => a i - symplectic_matrix_action (S i) τ).congr_fun fun L => congrArg complex_exponential_factor ?_
    rw [← greedy_orthogonal_outside (μ := rat_vec_to_complex_vec τ.1 - (r : ℂ)⁻¹ • int_vec_to_complex_vec (W L)) ?_ hy hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, symplectic_matrix_action, rat_cast_commutes_with_int_matrix_vec_mul,
        mulVec_sub]
      congr 1
      simp only [x, A]
      abel
    · simp only [mulVec_add, mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, s₁, ← hx,
        ← hW, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ poly_f, mul_assoc, mul_inv_cancel₀ poly_f]
      module
  let β : (Fin g → Fin r) → Fin g → ℂ := fun b j => (b j : ℕ) / r
  have rhs : ∀ b : pair_of_fin_functions (Fin g) r, HasSum (fun K : Fin m → Fin g → ℤ =>
      complex_exponential_factor (∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i => int_vec_to_complex_vec (K i) + A i *ᵥ β b.1)
      (complex_exponential_factor (rational_symplectic_form (scale_lattice_point_rat b) (r • τ) : ℚ) * ∏ i,
        gauss_sum_shifted Ω (cast_rat_to_real_pair (a i + symplectic_matrix_action (S i) (scale_lattice_point_rat b)))) := fun b => by
    refine ((pt fun i => a i + symplectic_matrix_action (S i) (scale_lattice_point_rat b)).mul_left
      _).congr_fun fun K => ?_
    rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
    congr 1
    have b₁ : rat_vec_to_complex_vec (scale_lattice_point_rat b).1 = β b.1 :=
      funext fun j => by simp [rat_vec_to_complex_vec_apply, scale_lattice_point_rat, β]
    have b₂ : rat_vec_to_complex_vec (scale_lattice_point_rat b).2 = β b.2 :=
      funext fun j => by simp [rat_vec_to_complex_vec_apply, scale_lattice_point_rat, β]
    have c₁ : ∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ) =
        2 * (int_vec_to_complex_vec (W K) ⬝ᵥ β b.2 + r * β b.1 ⬝ᵥ β b.2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, β, int_vec_to_complex_vec_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    have c₂ : ((rational_symplectic_form (scale_lattice_point_rat b) (r • τ) : ℚ) : ℂ) =
        r * β b.1 ⬝ᵥ rat_vec_to_complex_vec τ.2 - r * rat_vec_to_complex_vec τ.1 ⬝ᵥ β b.2 := by
      rw [← b₁, ← b₂]
      simp only [rational_symplectic_form, dotProduct, Finset.mul_sum, rat_vec_to_complex_vec_apply, Prod.smul_fst,
        Prod.smul_snd,
        Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have e₁ : ∑ i, x i ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = r * rat_vec_to_complex_vec τ.1 ⬝ᵥ β b.2 := by
      simp only [← matrix_vec_dot_transpose_identity]
      rw [← sum_dotProduct, ← hx, smul_dotProduct, smul_eq_mul]
    have e₂ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ y i = r * β b.1 ⬝ᵥ rat_vec_to_complex_vec τ.2 := by
      simp only [matrix_vec_dot_transpose_identity]
      rw [← dotProduct_sum, ← hy, dotProduct_smul, smul_eq_mul]
    have e₃ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = 2 * r * β b.1 ⬝ᵥ β b.2 := by
      simp only [matrix_vec_dot_transpose_identity]
      rw [← dotProduct_sum, s₂, dotProduct_smul, smul_eq_mul]
    have e₄ : ∑ i, int_vec_to_complex_vec (K i) ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = int_vec_to_complex_vec (W K) ⬝ᵥ β b.2 := by
      simp only [← matrix_vec_dot_transpose_identity]
      rw [← sum_dotProduct, ← hW]
    simp only [Prod.fst_add, Prod.snd_add, map_add, symplectic_matrix_action, rat_cast_commutes_with_int_matrix_vec_mul, b₁, b₂, c₁,
      c₂, extended_graph_type]
    change _ = _ + ∑ i, quadratic_form_expression_gaussian_sum_identities Ω (int_vec_to_complex_vec (K i) + (x i + A i *ᵥ β b.1))
      (y i + (A i)ᵀ *ᵥ β b.2)
      (x i + A i *ᵥ β b.1)
    simp only [show ∀ i, int_vec_to_complex_vec (K i) + (x i + A i *ᵥ β b.1) = int_vec_to_complex_vec
      (K i) + A i *ᵥ β b.1 + x i from
      fun i => by abel, quadratic_form_expression_gaussian_sum_identities, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    generalize (∑ i : Fin m, (_ : Fin g → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [add_dotProduct, dotProduct_add, ← Finset.mul_sum, Finset.sum_add_distrib,
      e₁, e₂, e₃, e₄]
    ring
  let w : (Fin m → Fin g → ℤ) → Fin g → Fin r := fun L j =>
    ⟨((-W L j) % r).toNat, by
      have := Int.emod_lt_of_pos (-W L j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-W L j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  have h_cubic_bound_8 : ∀ L v j, W (fun i => L i + S i *ᵥ v) j = W L j + 2 * r * v j := fun L v j => by
    simp only [W, mulVec_add, Finset.sum_add_distrib, s₃]
    rfl
  let J : (Fin m → Fin g → ℤ) → (Fin g → Fin r) × (Fin m → Fin g → ℤ) := fun L =>
    (w L, fun i => L i + S i *ᵥ fun j => (-W L j) / r)
  have h_sum_identity : ∀ L j, W (J L).2 j + (J L).1 j = r * ((-W L j) / r) := fun L j => by
    simp only [J, hw, h_cubic_bound_8]
    linear_combination Int.emod_add_mul_ediv (-W L j) r
  have inj : Function.Injective J := fun L L' e => funext fun i => by
    have a : (fun j => (-W L j) / r) = fun j => (-W L' j) / r := funext fun j => by
      have a := h_sum_identity L j
      rw [e, h_sum_identity, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
      exact a.symm
    have := congrFun (congrArg Prod.snd e) i
    simp only [J, a] at this
    exact add_right_cancel this
  let F : (Fin g → Fin r) × (Fin m → Fin g → ℤ) → ℂ := fun t => ∑ b : Fin g → Fin r,
    complex_exponential_factor (∑ j, 2 * ((W t.2 j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i => int_vec_to_complex_vec (t.2 i) + A i *ᵥ β t.1
  have tot : HasSum F (r ^ Fintype.card (Fin g) * ∏ i,
    gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - symplectic_matrix_action (S i) τ))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, root_of_unity_sum_divisibility hr]
      rw [ite_eq_right fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -W (fun i => t.2 i + S i *ᵥ (-u)) j = t.1 j + r * u j := fun j => by
        rw [h_cubic_bound_8, Pi.neg_apply]
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i => t.2 i + S i *ᵥ (-u),
        Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_)) (funext fun i => ?_)⟩
      · refine (hw _ j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · have : (fun j => -W (fun i => t.2 i + S i *ᵥ (-u)) j / r) = u := funext fun j => by
          rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add]
        simp only [J, this]
        rw [mulVec_neg, neg_add_cancel_right]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, root_of_unity_sum_divisibility hr]
      rw [ite_eq_left fun j => ⟨_, h_sum_identity L j⟩]
      congr 2
      funext i
      simp only [J, map_add, int_cast_commutes_with_int_matrix_vec_mul]
      rw [add_assoc, ← mulVec_add, sub_eq_add_neg, ← mulVec_neg]
      congr 2
      funext j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-W L j) r)
      rw [← hw] at this
      simp only [β, int_vec_to_complex_vec_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem identity_matrix_action_trivial (a : rational_pair_type (Fin g)) : symplectic_matrix_action 1 a = a := by
  simp [symplectic_matrix_action]

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end
