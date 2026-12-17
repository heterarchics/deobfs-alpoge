module
public import Proofs.fast_growing_iterate_bounds
public import Proofs.resultant_height_bounds_3
public import Proofs.height_extension_invariance_2
public import Proofs.valuation_log_sum_conditions

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

def prop_rational_bounded_by_g (g : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ g ∧ q.den ≤ g

def int_poly_bounded_by (g : ℕ) (f : ℤ[X]) : Prop := f.natDegree ≤ g ∧ ∀ i, |f.coeff i| ≤ (g : ℤ)

def number_field_bounded_by (g : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ g ∧ (discr F).natAbs ≤ g

def dist_is_bounded_rational {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop :=
  ∃ t : ℚ, prop_rational_bounded_by_g g t ∧ dist p q = t

section Field

variable {F : Type} [Field F] [NumberField F]

def poly_height_bounded_by (g : ℕ) (P : F[X]) : Prop := P.natDegree ≤ g ∧ ∀ k, ht (P.coeff k) ≤ g

def mv_poly_height_bounded_by (g : ℕ) (P : MvPolynomial (Fin 2) F) : Prop :=
  P.totalDegree ≤ g ∧ ∀ m, ht (P.coeff m) ≤ g

def normalized_log_height_at (P : F[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def normalized_log_height_avoiding (R : Finset F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

theorem poly_height_bounded_by.mono {g g' : ℕ} {P : F[X]} (h : poly_height_bounded_by g P) (hg : g ≤ g') :
    poly_height_bounded_by g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem mv_poly_height_bounded_by.mono {g g' : ℕ} {P : MvPolynomial (Fin 2) F} (h : mv_poly_height_bounded_by g P)
    (hg : g ≤ g') : mv_poly_height_bounded_by g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem number_field_bounded_by.mono {g g' : ℕ} (h : number_field_bounded_by g F) (hg : g ≤ g') : number_field_bounded_by g' F :=
  ⟨h.1.trans hg, h.2.trans hg⟩

end Field

theorem int_poly_bounded_by.mono {g g' : ℕ} {f : ℤ[X]} (h : int_poly_bounded_by g f) (hg : g ≤ g') :
    int_poly_bounded_by g' f :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

namespace prop_rational_bounded_by_g

variable {g g' : ℕ} {a b : ℚ}

theorem mono (h : prop_rational_bounded_by_g g a) (hg : g ≤ g') : prop_rational_bounded_by_g g' a := ⟨h.1.trans hg, h.2.trans hg⟩

theorem height_bounded_iff_mul_height_le : prop_rational_bounded_by_g g a ↔ Height.mulHeight₁ a ≤ g := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff, prop_rational_bounded_by_g]

theorem lam_ge_1 (h : prop_rational_bounded_by_g g a) : 1 ≤ g := a.den_pos.trans_le h.2

theorem mul (ha : prop_rational_bounded_by_g g a) (hb : prop_rational_bounded_by_g g' b) : prop_rational_bounded_by_g (g * g') (a * b) := by
  rw [height_bounded_iff_mul_height_le] at *
  refine (Height.mulHeight₁_mul_le a b).trans ?_
  push_cast
  exact mul_le_mul ha hb (Height.mulHeight₁_nonneg b) (Nat.cast_nonneg _)

theorem add (ha : prop_rational_bounded_by_g g a) (hb : prop_rational_bounded_by_g g' b) : prop_rational_bounded_by_g (2 * g * g') (a + b) := by
  rw [height_bounded_iff_mul_height_le] at *
  refine (Height.mulHeight₁_add_le a b).trans ?_
  rw [NumberField.totalWeight_eq_finrank, finrank_self, pow_one]
  push_cast
  gcongr

theorem tag_negate (ha : prop_rational_bounded_by_g g a) : prop_rational_bounded_by_g g (-a) := by
  rwa [height_bounded_iff_mul_height_le, Height.mulHeight₁_neg, ← height_bounded_iff_mul_height_le]

theorem sub_2 (ha : prop_rational_bounded_by_g g a) (hb : prop_rational_bounded_by_g g' b) : prop_rational_bounded_by_g (2 * g * g') (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.tag_negate

theorem mem_inv_x (ha : prop_rational_bounded_by_g g a) : prop_rational_bounded_by_g g a⁻¹ := by
  rwa [height_bounded_iff_mul_height_le, Height.mulHeight₁_inv, ← height_bounded_iff_mul_height_le]

theorem div_mem_set (ha : prop_rational_bounded_by_g g a) (hb : prop_rational_bounded_by_g g' b) : prop_rational_bounded_by_g (g * g') (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.mem_inv_x

theorem pow (ha : prop_rational_bounded_by_g g a) (k : ℕ) : prop_rational_bounded_by_g (g ^ k) (a ^ k) := by
  rw [height_bounded_iff_mul_height_le] at *
  rw [Height.mulHeight₁_pow]
  push_cast
  exact pow_le_pow_left₀ (Height.mulHeight₁_nonneg a) ha k

theorem sqrt_mem_set (ha : prop_rational_bounded_by_g g (a ^ 2)) : prop_rational_bounded_by_g g a := by
  rw [height_bounded_iff_mul_height_le] at *
  rw [Height.mulHeight₁_pow] at ha
  nlinarith [Height.one_le_mulHeight₁ a]

theorem natCast (n : ℕ) : prop_rational_bounded_by_g (n + 1) (n : ℚ) := by
  simp [prop_rational_bounded_by_g]

end prop_rational_bounded_by_g

theorem dist_is_bounded_rational.mono {α : Type} [PseudoMetricSpace α] {g g' : ℕ} {p q : α}
    (h : dist_is_bounded_rational g p q) (hg : g ≤ g') : dist_is_bounded_rational g' p q :=
  h.imp fun _ ht => ⟨ht.1.mono hg, ht.2⟩

theorem dist_is_bounded_rational.symm {α : Type} [PseudoMetricSpace α] {g : ℕ} {p q : α}
    (h : dist_is_bounded_rational g p q) : dist_is_bounded_rational g q p :=
  h.imp fun _ ht => ⟨ht.1, by rw [dist_comm, ht.2]⟩

def four_arg_sum_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def iterate_power (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

theorem four_arg_sum_is (A : ℕ → ℕ → ℕ → ℕ → ℕ) : good_function_structure_probabilistic_independence_bounds (four_arg_sum_bound A) := by
  refine ⟨fun b b' h => ?_, fun b => Nat.le_add_right _ _⟩
  have hr : Finset.range (b + 1) ⊆ Finset.range (b' + 1) := Finset.range_mono (by omega)
  have key {u u' : ℕ → ℕ} (hu : ∀ i, u i ≤ u' i) :
      ∑ i ∈ Finset.range (b + 1), u i ≤ ∑ i ∈ Finset.range (b' + 1), u' i :=
    (Finset.sum_le_sum fun i _ => hu i).trans (Finset.sum_le_sum_of_subset hr)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (by omega)
    (key fun _ => key fun _ => key fun _ => key fun _ => le_rfl))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem scaled_term_le_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : (b + 1) * A e H d n ≤ four_arg_sum_bound A b := by
  have key (u : ℕ → ℕ) {i : ℕ} (hi : i ≤ b) : u i ≤ ∑ j ∈ Finset.range (b + 1), u j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  exact ((key (A e H d) hn).trans (key (fun d => ∑ n ∈ _, A e H d n) hd)).trans
    ((key (fun H => ∑ d ∈ _, ∑ n ∈ _, A e H d n) hH).trans
      (key (fun e => ∑ H ∈ _, ∑ d ∈ _, ∑ n ∈ _, A e H d n) he))

theorem term_le_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : A e H d n ≤ four_arg_sum_bound A b :=
  le_trans (Nat.le_mul_of_pos_left _ b.succ_pos) (scaled_term_le_bound A he hH hd hn)

def global_height_bound_property (G : ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (f : ℤ[X]), d ≤ g → int_poly_bounded_by g f → (f.map (Int.castRingHom ℚ)).Separable →
    main_theorems_and_valuation_conditions (f.map (Int.castRingHom ℚ)) d (1 / ((g : ℝ) + 1)) fun L => L / d + (G g : ℝ)

def number_field_height_property (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), g₀ ≤ g → int_poly_bounded_by g f → (f.map (Int.castRingHom ℚ)).Separable →
    vojta_inequality_for_field F (f.map (Int.castRingHom ℚ)) (1 / ((g : ℝ) + 1)) (G g)

def height_bound_property_algebraic_height_bounds_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), int_poly_bounded_by g f → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ a b : ℤ, IsCoprime a b → b * homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) ≤
        (G g : ℝ) * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ)

variable {G : ℕ → ℕ}

theorem height_bound_from_four_var_bound {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : additive_height_bound C)
    (hG : ∀ b, four_arg_sum_bound C b ≤ G b) : global_height_bound_property G := by
  intro g d f hd hf hs F _ _ hF x hx
  have := (term_le_bound C hf.1 le_rfl hd le_rfl).trans (hG g)
  have h' : (C f.natDegree g d g : ℝ) ≤ G g := by exact_mod_cast this
  have h₁ := h f hs g d g hf.2 F hF x hx
  dsimp only at h₁ ⊢
  linarith

theorem height_bound_from_number_field_bound {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : diophantine_approximation_simple F C) (hG : ∀ b, four_arg_sum_bound (fun e H _ n => C e H n) b ≤ G b) (g₀ : ℕ) :
    number_field_height_property F G g₀ := by
  intro g f _ hf hs x hx
  have := (term_le_bound (fun e H _ n => C e H n) hf.1 le_rfl le_rfl le_rfl).trans (hG g)
  have h' : (C f.natDegree g g : ℝ) ≤ G g := by exact_mod_cast this
  linarith [h f hs g g hf.2 x hx]

theorem height_bound_from_five_var_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : multiplicative_height_bound_valuation_height_bounds_5 A)
    (hG : ∀ b, four_arg_sum_bound A b ≤ G b) {F : Type} [Field F] [NumberField F] {g₀ : ℕ}
    (hF : number_field_bounded_by g₀ F) : number_field_height_property F G g₀ := by
  intro g f hg hf hs x hx
  have := (scaled_term_le_bound A hf.1 le_rfl (hF.1.trans hg) le_rfl).trans (hG g)
  have h' : ((g : ℝ) + 1) * A f.natDegree g (finrank ℚ F) g ≤ G g := by exact_mod_cast this
  have hD : |(discr F : ℝ)| ≤ g := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hF.2.trans hg
  have hL : Real.log |(discr F : ℝ)| ≤ g := (Real.log_le_self (abs_nonneg _)).trans hD
  have h₁ := h f hs g _ g hf.2 F rfl x hx
  dsimp only at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) (A f.natDegree g (finrank ℚ F) g)]

theorem height_bound_from_three_var_bound {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_general K)
    (hG : ∀ g e, e ≤ g → K e g g ≤ G g) : height_bound_property_algebraic_height_bounds_2 G := by
  intro g f hf hs a b hab kernel_nonzero
  refine (h f hs g g hf.2 a b hab kernel_nonzero).trans ?_
  gcongr
  exact hG g _ hf.1

end valuation_height_bounds_4.algebraic_height_bounds
