import Proofs.theta_function_lattice_3
import Proofs.gaussian_class_analytic

namespace vanishing_ideal_cone_geometry

open Matrix MvPolynomial ring_automorphism_lifting.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}
namespace gauss_sum_quadratic_forms

theorem summable_product_factorization_gauss_sum_quadratic_forms {Z : Type} (R : ℕ) (f : Fin R → Z → ℂ) (h : ∀ i, Summable fun l => ‖f i l‖) :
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

def witt_vector_twist (Ω : Matrix n n ℂ) (m y x : n → ℂ) : ℂ := m ⬝ᵥ Ω *ᵥ m + 2 * m ⬝ᵥ y - x ⬝ᵥ y

theorem has_sum_exponential_quadratic (h : symmetric_positive_definite_imaginary Ω) {R : ℕ} (a : Fin R → pair_of_rational_vectors n) : HasSum (fun L : Fin R → n → ℤ =>
    ex (∑ i, witt_vector_twist Ω ((fun j => (L i j : ℂ)) + fun j => ((a i).1 j : ℂ)) (fun j => (a i).2 j)
      fun j => (a i).1 j)) (∏ i, gaussian_lattice_product Ω (replace_form (a i))) := by
  obtain ⟨c, c0, hc⟩ := posdef_lower_bound_complex_exponential_fundamentals h.2
  obtain ⟨s, e⟩ := summable_product_factorization_gauss_sum_quadratic_forms R (fun i (l : n → ℤ) => ex (embed_real_to_complex_complex_exponential_fundamentals (replace_form (a i)).1 ⬝ᵥ affine_transform Ω (replace_form (a i))) *
    ex ((fun j => (l j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (l j : ℂ)) + 2 • affine_transform Ω (replace_form (a i))))) fun i => by
      simp only [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (gaussian_quadratic_form_bound (half_pos c0)
        (fun x => by simpa [mul_div_cancel₀] using hc x) (fun i j => by simpa using (half_pos c0).le)
        fun j => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ j))
        (summable_gaussian_decay.mul_left _)).mul_left _
  simp only [tsum_mul_left] at e
  have := s.of_norm.hasSum
  rw [e] at this
  refine this.congr_fun fun L => ?_
  rw [complex_exp_finset_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← complex_exp_add_complex_exponential_fundamentals]
  congr 1
  have e1 : embed_real_to_complex_complex_exponential_fundamentals (replace_form (a i)).1 = fun j => ((a i).1 j : ℂ) := by funext j; simp [embed_real_to_complex_complex_exponential_fundamentals, replace_form]
  have e2 : embed_real_to_complex_complex_exponential_fundamentals (replace_form (a i)).2 = fun j => ((a i).2 j : ℂ) := by funext j; simp [embed_real_to_complex_complex_exponential_fundamentals, replace_form]
  rw [witt_vector_twist, affine_transform, e1, e2]
  generalize (fun j => ((a i).1 j : ℂ)) = x
  generalize (fun j => ((a i).2 j : ℂ)) = y
  generalize (fun j => (L i j : ℂ)) = l
  have : x ⬝ᵥ Ω *ᵥ l = l ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, two_smul, this]
  ring

omit [DecidableEq n] in
theorem greedy_orthogonal_outside {r : ℕ} (hr : r ≠ 0) (M : (n → ℂ) →ₗ[ℂ] n → ℂ) (u v : Fin (2 * r) → n → ℂ) :
    ∑ i, (u i - (r : ℂ)⁻¹ • ∑ j, u j) ⬝ᵥ M (v i - (r : ℂ)⁻¹ • ∑ j, v j) = ∑ i, u i ⬝ᵥ M (v i) := by
  have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  simp only [map_sub, map_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    Finset.sum_sub_distrib, smul_eq_mul, ← Finset.mul_sum, Finset.sum_const]
  simp only [← sum_dotProduct, ← dotProduct_sum, ← map_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [DecidableEq n] in
theorem centering_invariance_of_quadratic_form {r : ℕ} (hr : r ≠ 0) (m y x : Fin (2 * r) → n → ℂ) :
    ∑ i, witt_vector_twist Ω (m i - (r : ℂ)⁻¹ • ∑ j, m j) (y i - (r : ℂ)⁻¹ • ∑ j, y j)
      (x i - (r : ℂ)⁻¹ • ∑ j, x j) = ∑ i, witt_vector_twist Ω (m i) (y i) (x i) := by
  simp only [witt_vector_twist, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact congrArg₂ _ (congrArg₂ _ (greedy_orthogonal_outside hr Ω.mulVecLin m m) (congrArg _ (greedy_orthogonal_outside hr .id m y)))
    (greedy_orthogonal_outside hr .id x y)

theorem gauss_sum_vanishing_gauss_sum_quadratic_forms {r : ℕ} (hr : r ≠ 0) (w : n → ℤ) :
    ∑ b : n → Fin r, ex (∑ j, 2 * (w j : ℂ) / r * (b j : ℕ)) =
      if ∀ j, (r : ℤ) ∣ w j then (r : ℂ) ^ Fintype.card n else 0 := by
  have poly_f : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have power_2 : ∀ (t : ℂ) (k : ℕ), ex (t * k) = ex t ^ k := fun t k => by
    rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [complex_exp_finset_sum, power_2]
  rw [← Fintype.prod_sum fun j (k : Fin r) => ex (2 * (w j : ℂ) / r) ^ (k : ℕ)]
  split_ifs with H
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨u, hu⟩ := H j
    rw [hu, show 2 * ((r * u : ℤ) : ℂ) / r = 2 * u by push_cast; field_simp, complex_exp_two_mul_integer]
    simp
  · obtain ⟨j, hj⟩ := not_forall.1 H
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => ex (2 * (w j : ℂ) / r) ^ k), geom_sum_eq, ← power_2,
      div_mul_cancel₀ _ poly_f, complex_exp_two_mul_integer, sub_self, zero_div]
    intro e
    obtain ⟨u, hu⟩ := Complex.exp_eq_one_iff.1 e
    refine hj ⟨u, Int.cast_injective (α := ℂ) ?_⟩
    have p0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp at hu
    linear_combination hu

end gauss_sum_quadratic_forms

theorem linear_form_preservation (h : symmetric_positive_definite_imaginary Ω) {r : ℕ} (hr : r ≠ 0) :
    theta_function_axiomatization r (fun t => ex t) fun a => gaussian_lattice_product Ω (replace_form a) := by
  have := NeZero.mk hr
  have poly_f : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  refine ⟨fun s t => by rw [Rat.cast_add, complex_exp_add_complex_exponential_fundamentals], by simpa using complex_exp_integer_pi 1,
    fun a => ?_, fun a l hl => ?_, 0, fun a => ?_⟩
  · rw [← gaussian_even_symmetry]
    congr 1
    ext <;> simp [replace_form]
  · choose k₁ h₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.1 i trivial)
    choose k₂ h₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.2 i trivial)
    obtain rfl : l = (fun i => (k₁ i : ℚ), fun i => (k₂ i : ℚ)) := by
      ext i
      · simpa using (h₁ i).symm
      · simpa using (h₂ i).symm
    have := congrFun (h.gaussian_shift_on_base (k₁, k₂)) (replace_form a)
    rw [alg_ev_map, ← complex_exp_integer_pi, Pi.smul_apply, smul_eq_mul, ← eq_inv_mul_iff_mul_eq₀ (complex_exp_ne_zero_complex_exponential_fundamentals _),
      ← mul_assoc, ex, ← Complex.exp_neg, ex, ← Complex.exp_add] at this
    refine (congrArg _ (by ext <;> simp [replace_form, energy_vector])).trans (this.trans ?_)
    rw [ex]
    congr 2
    simp [alternating_dot_product, sym, replace_form, energy_vector, dotProduct, mul_comm]
    ring
  let x : Fin (2 * r) → n → ℂ := fun i j => (a i).1 j
  let y : Fin (2 * r) → n → ℂ := fun i j => (a i).2 j
  let G : (Fin (2 * r) → n → ℂ) → ℂ := fun d => ex (∑ i, gauss_sum_quadratic_forms.witt_vector_twist Ω (d i + x i) (y i) (x i))
  let c : (n → ℤ) → n → ℂ := fun l j => l j
  have cs : ∀ L : Fin (2 * r) → n → ℤ, c (∑ i, L i) = ∑ i, c (L i) := fun L => by
    funext j
    simp [c]
  have lhs : HasSum (fun L : Fin (2 * r) → n → ℤ => G fun i => c (L i) - (r : ℂ)⁻¹ • ∑ j, c (L j))
      (∏ i, gaussian_lattice_product Ω (replace_form (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    convert gauss_sum_quadratic_forms.has_sum_exponential_quadratic h fun i => a i - (r : ℚ)⁻¹ • ∑ j, a j using 2 with L
    refine congrArg ex ((gauss_sum_quadratic_forms.centering_invariance_of_quadratic_form hr _ _ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    congr 1 <;> funext j <;> simp [x, y, c, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    field_simp
    ring
  have rhs : ∀ b : connected_decomposition_group_action n r, HasSum (fun K : Fin (2 * r) → n → ℤ =>
      ex (∑ j, 2 * ((∑ i, K i j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i j => K i j + (b.1 j : ℕ) / r)
      (ex ((0 : connected_decomposition_group_action n r → ℚ) b + alternating_dot_product (scaled_rational_vector_pair b) (∑ j, a j) : ℚ) * ∏ i, gaussian_lattice_product Ω (replace_form (a i + scaled_rational_vector_pair b))) := fun b => by
    refine ((gauss_sum_quadratic_forms.has_sum_exponential_quadratic h fun i => a i + scaled_rational_vector_pair b).mul_left _).congr_fun fun K => ?_
    rw [← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals]
    congr 1
    simp only [gauss_sum_quadratic_forms.witt_vector_twist, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have : ∀ i, ((fun j => (K i j : ℂ) + (b.1 j : ℕ) / r) + x i) =
        (fun j => (K i j : ℂ)) + fun j => (((a i + scaled_rational_vector_pair b).1 j : ℚ) : ℂ) := fun i => by
      funext j
      simp [x, scaled_rational_vector_pair]
      ring
    simp only [this]
    rw [← sub_eq_zero]
    generalize (∑ i : Fin (2 * r), (_ : n → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [dotProduct, Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * r))))]
    simp only [alternating_dot_product, scaled_rational_vector_pair, x, y, dotProduct, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.add_apply,
      Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add]
    push_cast
    suffices e : ∀ A B C D E S T : n → ℂ, (∀ j, A j + B j - C j = S j - T j + D j - E j) →
      ∑ j, A j + (q + ∑ j, B j - ∑ j, C j) - (∑ j, S j - ∑ j, T j + (q + ∑ j, D j - ∑ j, E j)) = 0 from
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
    ex (∑ j, 2 * ((∑ i, t.2 i j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i j => t.2 i j + (t.1 j : ℕ) / r
  have tot : HasSum F (r ^ Fintype.card n * ∏ i, gaussian_lattice_product Ω (replace_form (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, gauss_sum_quadratic_forms.gauss_sum_vanishing_gauss_sum_quadratic_forms hr]
      rw [if_neg fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -∑ i, (t.2 i j - u j) = t.1 j + r * u j := fun j => by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i j => t.2 i j - u j, Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_))
        (funext₂ fun i j => ?_)⟩
      · refine (hw (fun i j => t.2 i j - u j) j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · simp only [J]
        rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add, sub_add_cancel]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, gauss_sum_quadratic_forms.gauss_sum_vanishing_gauss_sum_quadratic_forms hr]
      rw [if_pos fun j => ⟨_, h_sum_identity L j⟩]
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

theorem theta_function_axiomatization.map_of_injective_2 {R k k' : Type} [CommRing R] [Field k] [Field k'] {f : R →+* k}
    (hf : Function.Injective f) (g : R →+* k') {r : ℕ} {e : ℚ → R} {θ : pair_of_rational_vectors n → R} {c : k}
    (hc : c ≠ 0) (h : theta_function_axiomatization r (fun t => f (e t)) fun a => c * f (θ a)) :
    theta_function_axiomatization r (fun t => g (e t)) fun a => g (θ a) := by
  refine ⟨fun s t => ?_, ?_, fun a => ?_, fun a l hl => ?_, h.exists_beta_product_norm_inequality.imp fun d hd a => ?_⟩
  · rw [← map_mul]
    exact congrArg g (hf ((h.add s t).trans (map_mul f _ _).symm))
  · rw [show e 1 = -1 from hf (h.one.trans (by simp)), map_neg, map_one]
  · exact congrArg g (hf (mul_left_cancel₀ hc (h.even a)))
  · rw [← map_mul]
    exact congrArg g (hf (mul_left_cancel₀ hc ((h.affine_transform a l hl).trans (by rw [map_mul]; ring))))
  · have : (r : R) ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
        ∑ b, e (d b + alternating_dot_product (scaled_rational_vector_pair b) (∑ j, a j)) * ∏ i, θ (a i + scaled_rational_vector_pair b) :=
      hf (mul_left_cancel₀ (pow_ne_zero (2 * r) hc) (by
        have := hd a
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
        simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using this))
    simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using congrArg g this

end vanishing_ideal_cone_geometry
