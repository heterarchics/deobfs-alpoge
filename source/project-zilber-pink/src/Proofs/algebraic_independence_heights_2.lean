import Proofs.good_triples_height
import Proofs.root_ratio_coefficient_bounds
import Proofs.aeval_filtered_submodule_bound
import Proofs.poly_rename_algebraic_indep

set_option autoImplicit false
noncomputable section
namespace good_triples_height.K
open MvPolynomial Finset matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le)
open roth_type_height_bounds (eval_mod_p)

variable {α σ τ Ω : Type} [Field Ω] [Algebra ℂ Ω]

def section_retraction_structure (R : ℕ) (S : σ → ℂ) (x : σ → Ω) : Prop := (∀ P : MvPolynomial σ ℂ, aeval x P = 0 → aeval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, integer_matrix_properties f R (2 ^ R) → aeval S f = 0 → aeval x f = 0
def coeff_height_bound_algebraic_independence_heights_2 (m : Polynomial (MvPolynomial α ℤ)) (s : ℕ) : Prop := ∀ k, integer_matrix_properties (m.coeff k) s (2 ^ s)

theorem monotone_in_parameters_valuation_subring_separation_2 {f : MvPolynomial σ ℤ} {s s' : ℕ} (h : integer_matrix_properties f s (2 ^ s)) (l : s ≤ s') : integer_matrix_properties f s' (2 ^ s') :=
  h.mono l (pow_le_pow_right₀ one_le_two l)
theorem theta_series_reduction (s : ℕ) : integer_matrix_properties (0 : MvPolynomial σ ℤ) s (2 ^ s) := fun t ρ _ _ => by
  rw [map_zero, norm_zero]; positivity

theorem section_retraction_structure.comp {R R' : ℕ} {S : σ → ℂ} {x : σ → Ω} (h : section_retraction_structure R S x) (l : R' ≤ R) (e : τ → σ) : section_retraction_structure R' (S ∘ e) (x ∘ e) := by
  refine ⟨fun P u => ?_, fun f u v => ?_⟩
  · rw [← aeval_rename] at u ⊢; exact h.1 _ u
  · rw [← aeval_rename] at v ⊢
    exact h.2 _ (fun t ρ a b => by rw [aeval_rename]; exact monotone_in_parameters_valuation_subring_separation_2 u l _ ρ a fun i => b _) v

theorem section_retraction_structure.int {R : ℕ} {S : σ → ℂ} {x : σ → Ω} (h : section_retraction_structure R S x) {f : MvPolynomial σ ℤ} (u : aeval x f = 0) :
    aeval S f = 0 := by
  have := h.1 (map (algebraMap ℤ ℂ) f)
  simp only [aeval_map_algebraMap] at this
  exact this u

theorem option_eval_split {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (u : A) (z : σ → A) (Q : MvPolynomial (Option σ) k) :
    aeval (fun o => o.elim u z) Q = (optionEquivLeft k σ Q).eval₂ (aeval z : _ →ₐ[k] A).toRingHom u :=
  (RingHom.congr_fun (show (Polynomial.eval₂RingHom (aeval z : _ →ₐ[k] A).toRingHom u).comp
    (optionEquivLeft k σ).toRingEquiv.toRingHom = (aeval fun o : Option σ => o.elim u z : _ →ₐ[k] A).toRingHom from
    ringHom_ext (fun c => by simp [optionEquivLeft_C]) fun o => by
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]) Q).symm

theorem factorization_exponent_stability_result {A L : Type} [CommRing A] [Field L] [IsAlgClosed L] (φ : A →+* L) (β : A →+* ℂ) (hφ : Function.Injective φ)
    {m : Polynomial A} (lc : β m.leadingCoeff ≠ 0) {u : ℂ} (h : m.eval₂ β u = 0) :
    ∃ y, m.eval₂ φ y = 0 ∧ ∀ p : Polynomial A, p.eval₂ φ y = 0 → p.eval₂ β u = 0 := by
  obtain ⟨S, χ, ψ, h1, h2, h3⟩ := transcendence_approximation_main.R.spec φ β hφ lc
  have e1 := RingHom.ext (f := S.subtype.comp χ) h1
  have e2 := RingHom.ext (f := ψ.comp χ) h2
  have h4 := (IsAlgClosed.splits ((m.map χ).map S.subtype)).eq_prod_roots
  have h5 : ∀ r ∈ ((m.map χ).map S.subtype).roots, m.eval₂ φ r = 0 := fun r hr => by
    rw [← e1, ← Polynomial.eval_map, ← Polynomial.map_map]; exact (Polynomial.mem_roots'.1 hr).2
  generalize ((m.map χ).map S.subtype).roots = s at h4 h5
  lift s to Multiset S using fun r hr => h3 _ r dvd_rfl (h5 r hr)
  have reduction_coordinate_height_dichotomy : m.map χ = Polynomial.C (χ m.leadingCoeff) * (s.map fun r => Polynomial.X - Polynomial.C r).prod :=
    Polynomial.map_injective S.subtype Subtype.val_injective (h4.trans (by
      rw [Polynomial.map_map, Polynomial.leadingCoeff_map_of_injective (e1 ▸ hφ)]
      simp [Polynomial.map_multiset_prod]))
  rw [← e2, ← Polynomial.eval₂_map, reduction_coordinate_height_dichotomy, Polynomial.eval₂_mul, Polynomial.eval₂_C, h2, mul_eq_zero_iff_left lc,
    Polynomial.eval₂_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h
  obtain ⟨r, hr, z_sub_x_ne_zero⟩ := Multiset.mem_map.1 h
  obtain rfl : u = ψ r := sub_eq_zero.1 (by simpa using z_sub_x_ne_zero)
  refine ⟨r, h5 _ (Multiset.mem_map_of_mem _ hr), fun p v => ?_⟩
  rw [← e2, ← Polynomial.hom_eval₂, show p.eval₂ χ r = 0 from Subtype.ext
    ((Polynomial.hom_eval₂ p χ S.subtype r).trans (by rw [e1]; exact v)), map_zero]

theorem root_extension_with_independence [IsAlgClosed Ω] {a : α → ℂ} {x : α → Ω} (h : ∀ P : MvPolynomial α ℂ, aeval x P = 0 → aeval a P = 0)
    {B : Type} [CommRing B] (j : B →+* MvPolynomial α ℂ) {m : Polynomial B} (lc : aeval a (j m.leadingCoeff) ≠ 0) {u : ℂ}
    (hu : m.eval₂ ((aeval a : _ →ₐ[ℂ] ℂ).toRingHom.comp j) u = 0) :
    ∃ y, m.eval₂ ((aeval x : _ →ₐ[ℂ] Ω).toRingHom.comp j) y = 0 ∧ ∀ P : MvPolynomial (Option α) ℂ,
      aeval (fun o => o.elim y x) P = 0 → aeval (fun o => o.elim u a) P = 0 := by
  obtain ⟨A, _, π, φ, β, h1, h2, h3⟩ : ∃ (A : Type) (_ : CommRing A) (π : MvPolynomial α ℂ →+* A) (φ : A →+* Ω)
      (β : A →+* ℂ), Function.Injective φ ∧ φ.comp π = (aeval x : _ →ₐ[ℂ] Ω).toRingHom ∧
        β.comp π = (aeval a : _ →ₐ[ℂ] ℂ).toRingHom :=
    ⟨_, _, Ideal.Quotient.mk _, _, Ideal.Quotient.lift _ (aeval a : _ →ₐ[ℂ] ℂ).toRingHom h,
      RingHom.kerLift_injective (aeval x : _ →ₐ[ℂ] Ω).toRingHom, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  have l1 : β ((π.comp j) m.leadingCoeff) ≠ 0 := (RingHom.congr_fun h3 _).trans_ne lc
  obtain ⟨y, one_le_y_x, y2⟩ := factorization_exponent_stability_result φ β h1 (m := m.map (π.comp j)) (u := u) (by
    rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ fun v => l1 (by rw [v, map_zero])]) (by
    rwa [Polynomial.eval₂_map, ← RingHom.comp_assoc, h3])
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, h2] at one_le_y_x
  refine ⟨y, one_le_y_x, fun P v => ?_⟩
  have := y2 ((optionEquivLeft ℂ α P).map π)
  rw [Polynomial.eval₂_map, Polynomial.eval₂_map, h2, h3, ← option_eval_split, ← option_eval_split] at this
  exact this v

omit [Algebra ℂ Ω] in
theorem truncated_composition_in_kernel {a : α → ℂ} {u : ℂ} {x : α → Ω} {y : Ω} {Y Y' N : ℕ}
    (hx : ∀ g : MvPolynomial α ℤ, integer_matrix_properties g Y' (2 ^ Y') → aeval a g = 0 → aeval x g = 0)
    (hm : ∀ f, f.natDegree < N → coeff_height_bound_algebraic_independence_heights_2 f Y' → eval_mod_p a u f = 0 → aeval a f.leadingCoeff ≠ 0 → ∃ m, m.natDegree ≤ f.natDegree ∧
      coeff_height_bound_algebraic_independence_heights_2 m Y ∧ eval_mod_p a u m = 0 ∧ eval_mod_p x y m = 0 ∧ aeval x m.leadingCoeff ≠ 0) (n : ℕ) :
    n ≤ N → ∀ s f, s + n * (Y + 1) ≤ Y' → f.natDegree < n → coeff_height_bound_algebraic_independence_heights_2 f s → eval_mod_p a u f = 0 → eval_mod_p x y f = 0 := by
  induction n with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn s f h1 h2 h3 h4
    rw [add_one_mul] at h1
    by_cases c : aeval a f.leadingCoeff = 0
    · have e : ∀ (F : Type) [Field F] (t : α → F) (v : F), aeval t f.leadingCoeff = 0 →
          eval_mod_p t v f = eval_mod_p t v f.eraseLead := fun F _ t v h => by
        conv_lhs => rw [← f.eraseLead_add_C_mul_X_pow]
        rw [eval_mod_p, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        exact add_eq_left.2 (mul_eq_zero_of_left h _)
      rw [e _ x y (hx _ (monotone_in_parameters_valuation_subring_separation_2 (h3 _) (by omega)) c)]
      rcases f.eraseLead_natDegree_lt_or_eraseLead_eq_zero with v | v
      · refine ih (by omega) s _ (by omega) (by omega) (fun k => ?_) ((e _ a u c).symm.trans h4)
        rw [Polynomial.eraseLead_coeff]
        split_ifs
        exacts [theta_series_reduction s, h3 k]
      · rw [v, eval_mod_p, Polynomial.eval₂_zero]
    obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ := hm f (by omega) (fun k => monotone_in_parameters_valuation_subring_separation_2 (h3 k) (by omega)) h4 c
    have d := Polynomial.natDegree_cancelLeads_lt_of_natDegree_le_natDegree m1 (Nat.pos_of_ne_zero fun v => c (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero v, eval_mod_p, Polynomial.eval₂_C] at h4
      rwa [Polynomial.leadingCoeff, v]))
    have e : ∀ (F : Type) [Field F] (t : α → F) (v : F), eval_mod_p t v m = 0 →
        eval_mod_p t v (m.cancelLeads f) = aeval t m.leadingCoeff * eval_mod_p t v f := fun F _ t v h => by
      rw [eval_mod_p] at h
      rw [Polynomial.cancelLeads, Nat.sub_eq_zero_of_le m1, pow_zero, mul_one, eval_mod_p, Polynomial.eval₂_sub,
        Polynomial.eval₂_mul, Polynomial.eval₂_mul, h, mul_zero, sub_zero, Polynomial.eval₂_C]
      rfl
    refine (mul_eq_zero.1 ((e _ x y galois_division_valuation).symm.trans (ih (by omega) (s + Y + 1) _ (by omega) (by omega) (fun k => ?_)
      (by rw [e _ a u ad_J_is_idempotent_cubed, h4, mul_zero])))).resolve_left transfer_integral_closure
    rw [Polynomial.cancelLeads, Nat.sub_eq_zero_of_le m1, pow_zero, mul_one, mul_assoc, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    refine ((((double_poly_map _).mul (h3 k)).mono (add_comm Y s).le le_rfl).sub_2 ((h3 _).mul (D' := Y) (B' := 2 ^ Y) ?_)).mono
      (Nat.le_succ _) (le_of_eq (by ring))
    split_ifs
    exacts [double_poly_map _, theta_series_reduction Y]

theorem support_function_set [Fintype σ] {f : MvPolynomial σ ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    f.support.card ≤ (D + 1) ^ Fintype.card σ := by
  classical
  exact (card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (D + 1)) DFunLike.coe (fun m hm => mem_coe.2
    (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans
      ((degreeOf_le_totalDegree _ _).trans h))))) DFunLike.coe_injective.injOn).trans_eq (by simp)

theorem injective_map_reflects {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : f.totalDegree ≤ D) (h' : ∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B) :
    integer_matrix_properties f D (f.support.card * B) := by
  have := integer_matrix_properties.height_sum_le_bounded_arithmetic_instances_3 f.support (f := fun μ => monomial μ (f.coeff μ)) (D := D) (B := B) fun μ hμ t ρ a b => by
    rw [aeval_monomial, norm_mul, Finsupp.prod, norm_prod]
    refine mul_le_mul (by simpa using h' μ) ((prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (b i) _)).trans ?_) (prod_nonneg fun _ _ => norm_nonneg _)
      ((abs_nonneg _).trans (h' μ))
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ a ((le_totalDegree hμ).trans h)
  rwa [← f.as_sum] at this

theorem coeff_existence_over_K [Fintype α] {R : ℕ} {f : MvPolynomial (Option α) ℤ} (h : integer_matrix_properties f R (2 ^ R)) (hα : Fintype.card α ≤ R) :
    (optionEquivLeft ℤ α f).natDegree ≤ R ∧ coeff_height_bound_algebraic_independence_heights_2 (optionEquivLeft ℤ α f) ((R + 1) ^ 2) := by
  obtain ⟨h1, h2⟩ := form_preservation_diophantine.poly_q_is _ f _ _ h
  refine ⟨(natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans h1), fun k => ?_⟩
  have h3 := (totalDegree_coeff_optionEquivLeft_le _ _ f k).trans h1
  refine (injective_map_reflects h3 (B := 2 ^ R) fun μ => by rw [optionEquivLeft_coeff_coeff]; exact h2 _).mono (by nlinarith) ?_
  have h4 := (support_function_set h3).trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self _).trans (Nat.pow_le_pow_right (by positivity) hα))
  exact_mod_cast (Nat.mul_le_mul_right _ h4).trans (by
    rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith))

theorem one_2 [IsAlgClosed Ω] [Fintype α] {R : ℕ} (hR : growth_param_conditions R) (hα : Fintype.card α ≤ R) {a : α → ℂ} (u : ℂ) {x : α → Ω}
    (h : section_retraction_structure (iterated_power_tower_bounded_height_finiteness 5 R) a x) : ∃ y, section_retraction_structure R (fun o : Option α => o.elim u a) fun o => o.elim y x := by
  have w_is_grade_zero : ((R + 1) ^ 2) ^ (R + 3) ≤ iterated_power_tower_bounded_height_finiteness 5 R :=
    Le.pow (Le.pow (j := 1) (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) Le.rational_num_bound) (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) hR
  have w_of_EE_identity : R + 3 ≤ (R + 1) ^ 2 := by have : 65536 ≤ R := hR; nlinarith
  have co := fun f u => @coeff_existence_over_K α _ R f u hα
  generalize (R + 1) ^ 2 = W, iterated_power_tower_bounded_height_finiteness 5 R = Z at *
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Prop, ∀ i d, G i d ↔ ∃ m, m.natDegree < d ∧ coeff_height_bound_algebraic_independence_heights_2 m (W ^ (i + 1)) ∧ eval_mod_p a u m = 0 ∧
    aeval a m.leadingCoeff ≠ 0 := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨i, d, hi, g1, g2⟩ : ∃ i d, i + d = R + 1 ∧ (i = 0 ∨ G i (d + 1)) ∧ ¬ G (i + 1) d := by
    by_contra! c
    have : ∀ i d, i + d = R + 1 → G (i + 1) d := fun i => by
      induction i with
      | zero => exact fun d e => c 0 d e (.inl rfl)
      | succ i ih => exact fun d e => c _ d e (.inr (ih _ (by omega)))
    exact ((hG _ _).1 (this _ 0 rfl)).elim fun _ v => Nat.not_lt_zero _ v.1
  have e : ∀ (F : Type) [Field F] [Algebra ℂ F] (t : α → F), (aeval t : _ →ₐ[ℂ] F).toRingHom.comp (map (algebraMap ℤ ℂ)) =
      (aeval t : _ →ₐ[ℤ] F).toRingHom := fun F _ _ t => RingHom.ext fun f => aeval_map_algebraMap ℂ t f
  obtain ⟨y, one_le_y_x, y2⟩ : ∃ y : Ω, (∀ P : MvPolynomial (Option α) ℂ, aeval (fun o => o.elim y x) P = 0 →
      aeval (fun o => o.elim u a) P = 0) ∧ (i = 0 ∨ ∃ m, m.natDegree ≤ d ∧ coeff_height_bound_algebraic_independence_heights_2 m (W ^ (i + 1)) ∧ eval_mod_p a u m = 0 ∧
        eval_mod_p x y m = 0 ∧ aeval x m.leadingCoeff ≠ 0) := by
    rcases g1 with g1 | g1
    · exact (root_extension_with_independence h.1 C (m := Polynomial.X - Polynomial.C u) (u := u) (by simp) (by simp)).imp fun y v => ⟨v.2, .inl g1⟩
    · obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := (hG _ _).1 g1
      obtain ⟨y, v1, v2⟩ := root_extension_with_independence h.1 (map (algebraMap ℤ ℂ)) (m := m) (u := u) (by rwa [aeval_map_algebraMap])
        (by rw [e]; exact ad_J_is_idempotent_cubed)
      rw [e] at v1
      exact ⟨y, v2, .inr ⟨m, by omega, double_poly_map, ad_J_is_idempotent_cubed, v1, mt h.int galois_division_valuation⟩⟩
  refine ⟨y, one_le_y_x, fun f f1 f2 => ?_⟩
  rw [option_eval_split] at f2 ⊢
  have p1 : W ≤ W ^ (i + 1) := Nat.le_self_pow (Nat.succ_ne_zero i) W
  refine truncated_composition_in_kernel (N := R + 1) (Y := W ^ (i + 1)) (Y' := W ^ (i + 1 + 1)) (fun g v => h.2 g (monotone_in_parameters_valuation_subring_separation_2 v ((Nat.pow_le_pow_right
    (by omega) (by omega)).trans w_is_grade_zero))) (fun f v1 v2 v3 bound_g_by_beta_J => ?_) _ le_rfl W _ (by
      rw [pow_succ' W (i + 1)]; exact le_trans (by rw [mul_add_one, add_mul, add_mul]; omega) (Nat.mul_le_mul_right _ w_of_EE_identity))
    (Nat.lt_succ_of_le (co f f1).1) (co f f1).2 f2
  have := not_lt.1 fun v => g2 ((hG _ _).2 ⟨f, v, v2, v3, bound_g_by_beta_J⟩)
  exact (y2.resolve_left (by omega)).imp fun m v => ⟨v.1.trans this, v.2⟩

theorem cone_module_from_family [IsAlgClosed Ω] [Fintype α] {a : α → ℂ} {x : α → Ω} (n : ℕ) : ∀ R, growth_param_conditions R → Fintype.card α + n ≤ R →
    ∀ b : Fin n → ℂ, section_retraction_structure (iterated_power_tower_bounded_height_finiteness (5 * n) R) a x → ∃ y, section_retraction_structure R (Sum.elim a b) (Sum.elim x y) := by
  induction n with
  | zero =>
    refine fun R _ _ b h => ⟨Fin.elim0, ?_⟩
    convert h.comp (approximation_growth_bounds.iterate_extensive _ R) (Sum.elim id Fin.elim0) using 1 <;>
      exact _root_.funext (Sum.rec (fun _ => rfl) fun i : Fin 0 => i.elim0)
  | succ n ih =>
    intro R hR c b h
    obtain ⟨y, hy⟩ := ih _ (hR.iterated_power_tower_bounded_height_finiteness 5) (le_trans (by omega) (approximation_growth_bounds.iterate_extensive 5 R)) (Fin.tail b) (by rwa [approximation_growth_bounds.polynomial_ring_hom_composition])
    obtain ⟨z, hz⟩ := one_2 hR (by simp; omega) (b 0) hy
    refine ⟨Fin.cons z y, ?_⟩
    convert hz.comp le_rfl (Sum.elim (fun i => some (.inl i)) (Fin.cons none fun j => some (.inr j))) using 1 <;>
      exact _root_.funext (Sum.rec (fun _ => rfl) (Fin.cases rfl fun _ => rfl))

theorem E_diag_sandwich_identity {R : ℕ} {S : σ → ℂ} {x : σ → Ω} {q : Ideal (MvPolynomial σ ℂ)} (hq : q.IsPrime)
    (h : ∀ P, aeval x P = 0 ↔ P ∈ q) : bounded_prime_ideal R S q ↔ section_retraction_structure R S x := by
  have e : ∀ f, map (Int.castRingHom ℂ) f ∈ q ↔ aeval x f = 0 := fun f =>
    (h _).symm.trans (Eq.congr_left (aeval_map_algebraMap ℂ x f))
  simp only [bounded_prime_ideal, section_retraction_structure, h, e, hq, true_and]
  rfl

theorem existence_bound_constant {β : Type} [Fintype α] [Fintype β] {R : ℕ} (hR : growth_param_conditions R) (hα : Fintype.card α ≤ R + R) (hβ : Fintype.card β ≤ R)
    {a : α → ℂ} (b : β → ℂ) {q' : Ideal (MvPolynomial α ℂ)} (h : bounded_prime_ideal (E 2 R) a q') :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x : α → L) (y : β → L), section_retraction_structure R (Sum.elim a b) (Sum.elim x y) ∧
      ∀ P, aeval x P = 0 ↔ P ∈ q' := by
  have := h.1
  obtain ⟨F, _, _, x, hx⟩ := transcendence_approximation_main.R.injective_ring_hom_existence q'
  have e : ∀ P, aeval (fun i => IsScalarTower.toAlgHom ℂ F (AlgebraicClosure F) (x i)) P = 0 ↔ P ∈ q' := fun P => by
    rw [← comp_aeval_apply, map_eq_zero, hx]
  have height_zero_real : 65536 ≤ R := hR
  have r1 : 3 * R ≤ iterated_power_tower_bounded_height_finiteness 1 R := Le.mul Le.rational_num_bound (Le.le_of_le_R le_rfl) hR
  have r2 : iterated_power_tower_bounded_height_finiteness (5 * Fintype.card β) (iterated_power_tower_bounded_height_finiteness 1 R) ≤ E 2 R :=
    (approximation_growth_bounds.polynomial_ring_hom_composition _ 1 R).trans_le ((approximation_growth_bounds.iterated_op_monotone (by omega) R).trans (approximation_growth_bounds.ultrafilter_prod hR le_rfl))
  obtain ⟨y, hy⟩ := cone_module_from_family _ _ (hR.iterated_power_tower_bounded_height_finiteness 1) (by omega) (b ∘ (Fintype.equivFin β).symm) (((E_diag_sandwich_identity h.1 e).1 h).comp r2 id)
  refine ⟨_, _, _, _, y ∘ Fintype.equivFin β, ?_, e⟩
  convert hy.comp (approximation_growth_bounds.iterate_extensive 1 R) (Sum.map id (Fintype.equivFin β)) using 1 <;>
    exact _root_.funext (Sum.rec (fun _ => rfl) fun j => by simp)

theorem h_mu_property : ideal_extension_sum := fun α β _ _ R hR hα hβ a b q' h => by
  obtain ⟨L, _, _, x, y, h1, h2⟩ := existence_bound_constant hR (by omega) hβ b h
  exact ⟨RingHom.ker (aeval (Sum.elim x y)), (E_diag_sandwich_identity (RingHom.ker_isPrime _) fun _ => Iff.rfl).2 h1, fun P => by
    rw [RingHom.mem_ker, aeval_rename, ← h2]; rfl⟩

end good_triples_height.K
