import Mathlib
import Proofs.galois_subgroup_conditions
import Proofs.frobenius_height_conjecture
import Proofs.spectral_torsion_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix NumberField Module
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds analytic_path_structure weight_space_structure)

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def matrix_add_unit_border (y : Matrix κ κ R) : Matrix (Option κ) (Option κ) R := fun a b =>
  match a, b with
  | some a, some b => y a b
  | none, none => 1
  | _, _ => 0

lemma matrix_add_unit_border_mul (y z : Matrix κ κ R) : matrix_add_unit_border (y * z) = matrix_add_unit_border y * matrix_add_unit_border z := by
  ext a b
  cases a <;> cases b <;> simp [matrix_add_unit_border, Matrix.mul_apply, Fintype.sum_option]

lemma matrix_add_unit_border_one : matrix_add_unit_border (1 : Matrix κ κ R) = 1 := by
  ext a b
  cases a <;> cases b <;> simp [matrix_add_unit_border, Matrix.one_apply]

lemma matrix_add_unit_border_map {S : Type} [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    matrix_add_unit_border (y.map f) = (matrix_add_unit_border y).map f := by
  ext a b
  cases a <;> cases b <;> simp [matrix_add_unit_border]

end

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def matrix_kronecker_power (k : ℕ) (Y : Matrix ι ι R) : Matrix (Fin k → ι) (Fin k → ι) R := fun a b => ∏ t, Y (a t) (b t)

lemma matrix_kronecker_power_mul (k : ℕ) (Y Z : Matrix ι ι R) : matrix_kronecker_power k (Y * Z) = matrix_kronecker_power k Y * matrix_kronecker_power k Z := by
  ext a b
  simp only [matrix_kronecker_power, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma matrix_kronecker_power_one (k : ℕ) : matrix_kronecker_power k (1 : Matrix ι ι R) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [matrix_kronecker_power, Matrix.one_apply]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Matrix.one_apply, ht])

lemma matrix_kronecker_power_map {S : Type} [CommRing S] (f : R →+* S) (k : ℕ) (Y : Matrix ι ι R) :
    matrix_kronecker_power k (Y.map f) = (matrix_kronecker_power k Y).map f := by
  ext a b
  simp [matrix_kronecker_power, map_prod]

lemma matrix_kronecker_power_cons (k : ℕ) (Y : Matrix ι ι R) (x x' : ι) (p q : Fin k → ι) :
    matrix_kronecker_power (k + 1) Y (Fin.cons x p) (Fin.cons x' q) = Y x x' * matrix_kronecker_power k Y p q := by
  simp [matrix_kronecker_power, Fin.prod_univ_succ]

end

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def expressible_as_kronecker_bilinear (k : ℕ) (f : Matrix κ κ R → R) : Prop :=
  ∃ w : (Fin k → Option κ) → (Fin k → Option κ) → R, ∀ y, f y = ∑ p, ∑ q, w p q * matrix_kronecker_power k (matrix_add_unit_border y) p q

lemma zero_function_expressible (k : ℕ) : expressible_as_kronecker_bilinear k (fun _ : Matrix κ κ R => 0) :=
  ⟨fun _ _ => 0, fun y => by simp⟩

lemma expressible_add_closed {k : ℕ} {f g : Matrix κ κ R → R} (hf : expressible_as_kronecker_bilinear k f) (hg : expressible_as_kronecker_bilinear k g) :
    expressible_as_kronecker_bilinear k (fun y => f y + g y) := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  refine ⟨fun p q => w p q + w' p q, fun y => ?_⟩
  dsimp only
  rw [hw y, hw' y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma poly_degree_mul_scalar {k : ℕ} (c : R) {f : Matrix κ κ R → R} (hf : expressible_as_kronecker_bilinear k f) :
    expressible_as_kronecker_bilinear k (fun y => c * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun p q => c * w p q, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma poly_degree_const_one (k : ℕ) : expressible_as_kronecker_bilinear k (fun _ : Matrix κ κ R => 1) := by
  refine ⟨fun p q => if p = (fun _ => none) ∧ q = (fun _ => none) then 1 else 0, fun y => ?_⟩
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq', matrix_kronecker_power, matrix_add_unit_border]

omit [Fintype κ] in
lemma fin_succ_option_sum_decompose {M : Type} [AddCommMonoid M] [Fintype κ] {k : ℕ} (F : (Fin (k + 1) → Option κ) → M) :
    ∑ P, F P = ∑ x, ∑ p : Fin k → Option κ, F (Fin.cons x p) := by
  rw [← (Fin.consEquiv fun _ => Option κ).sum_comp, Fintype.sum_prod_type]
  rfl

lemma poly_degree_option_extend_mul {k : ℕ} (u v : Option κ) {f : Matrix κ κ R → R} (hf : expressible_as_kronecker_bilinear k f) :
    expressible_as_kronecker_bilinear (k + 1) (fun y => matrix_add_unit_border y u v * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun P Q => if P 0 = u ∧ Q 0 = v then w (Fin.tail P) (Fin.tail Q) else 0, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  symm
  rw [fin_succ_option_sum_decompose]
  have : ∀ (x : Option κ) (p : Fin k → Option κ), (∑ Q, (if (Fin.cons x p : Fin (k + 1) → Option κ) 0 = u ∧ Q 0 = v
      then w (Fin.tail (Fin.cons x p : Fin (k + 1) → Option κ)) (Fin.tail Q) else 0) *
      matrix_kronecker_power (k + 1) (matrix_add_unit_border y) (Fin.cons x p) Q) =
      if x = u then ∑ q, w p q * (matrix_add_unit_border y u v * matrix_kronecker_power k (matrix_add_unit_border y) p q) else 0 := by
    intro x p
    rw [fin_succ_option_sum_decompose]
    simp only [Fin.cons_zero, Fin.tail_cons, matrix_kronecker_power_cons]
    by_cases hx : x = u
    · subst hx
      simp only [true_and, if_true]
      rw [Finset.sum_eq_single v]
      · simp only [if_true]
        try exact Finset.sum_congr rfl fun q _ => by ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ v) h
    · simp [hx]
  simp only [this]
  rw [Finset.sum_eq_single u]
  · simp only [if_true]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma poly_degree_monotone_valuation_integrality_spectral {j k : ℕ} (hjk : j ≤ k) {f : Matrix κ κ R → R} (hf : expressible_as_kronecker_bilinear j f) : expressible_as_kronecker_bilinear k f := by
  induction k, hjk using Nat.le_induction with
  | base => exact hf
  | succ k _ ih =>
    have := poly_degree_option_extend_mul (none : Option κ) none ih
    simpa [matrix_add_unit_border] using this

lemma poly_degree_pow_entry_mul {j : ℕ} (a : κ × κ) (b : ℕ) {f : Matrix κ κ R → R} (hf : expressible_as_kronecker_bilinear j f) :
    expressible_as_kronecker_bilinear (j + b) (fun y => y a.1 a.2 ^ b * f y) := by
  induction b with
  | zero => simpa using hf
  | succ b ih =>
    have := poly_degree_option_extend_mul (some a.1) (some a.2) ih
    rw [← add_assoc]
    convert this using 2 with y
    simp [matrix_add_unit_border, pow_succ]
    ring

lemma poly_degree_monomial_product (α : κ × κ →₀ ℕ) :
    expressible_as_kronecker_bilinear (α.sum fun _ e => e) (fun y : Matrix κ κ R => α.prod fun x e => y x.1 x.2 ^ e) := by
  induction α using Finsupp.induction with
  | zero => simpa using poly_degree_const_one (R := R) (κ := κ) 0
  | single_add a b f ha hb ih =>
    have h := poly_degree_pow_entry_mul (R := R) a b ih
    have hs : ((Finsupp.single a b + f).sum fun _ e => e) = (f.sum fun _ e => e) + b := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, add_comm]
    rw [hs]
    convert h using 2 with y
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]

lemma poly_degree_mv_eval (k : ℕ) (P : MvPolynomial (κ × κ) R) (hP : P.totalDegree ≤ k) :
    expressible_as_kronecker_bilinear k (fun y : Matrix κ κ R => MvPolynomial.eval (fun x => y x.1 x.2) P) := by
  have key : ∀ s : Finset (κ × κ →₀ ℕ), s ⊆ P.support →
      expressible_as_kronecker_bilinear k (fun y : Matrix κ κ R => ∑ α ∈ s, P.coeff α * α.prod fun x e => y x.1 x.2 ^ e) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using zero_function_expressible (R := R) (κ := κ) k
    | insert a s ha ih =>
      intro hs
      have h1 := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      have total_coeff_degree : (a.sum fun _ e => e) ≤ k :=
        (MvPolynomial.le_totalDegree (hs (Finset.mem_insert_self a s))).trans hP
      have h2 := poly_degree_mul_scalar (P.coeff a) (poly_degree_monotone_valuation_integrality_spectral total_coeff_degree (poly_degree_monomial_product (R := R) a))
      have := expressible_add_closed h2 h1
      convert this using 2 with y
      rw [Finset.sum_insert ha]
  convert key P.support subset_rfl using 2 with y
  rw [MvPolynomial.eval_eq]
  rfl

end

section
variable {l : ℕ} [Fact l.Prime]

lemma identity_matrix_entry_norm_le_one {ι : Type} [DecidableEq ι] (a b : ι) : ‖(1 : Matrix ι ι ℚ_[l]) a b‖ ≤ 1 := by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

lemma matrix_power_entry_norm_bound {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (Y : Matrix ι ι ℚ_[l]) (hY : ∀ p q, ‖Y p q - (1 : Matrix ι ι ℚ_[l]) p q‖ ≤ r) (k : ℕ) :
    ∀ a b, ‖matrix_kronecker_power k Y a b - (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) a b‖ ≤ r := by
  induction k with
  | zero =>
    intro a b
    have : a = b := Subsingleton.elim a b
    subst this
    simp [matrix_kronecker_power, hr0]
  | succ k ih =>
    intro a b
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, matrix_kronecker_power_cons]
    have house_one_le_one_house_function_and_theta_polynomials : (1 : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℚ_[l]) (Fin.cons (a 0) (Fin.tail a))
        (Fin.cons (b 0) (Fin.tail b)) =
        (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0) * (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b) := by
      simp only [Matrix.one_apply, Fin.cons_inj]
      by_cases h1 : a 0 = b 0 <;> by_cases h2 : Fin.tail a = Fin.tail b <;> simp [h1, h2]
    rw [house_one_le_one_house_function_and_theta_polynomials]
    have hx := hY (a 0) (b 0)
    have hT := ih (Fin.tail a) (Fin.tail b)
    set x := Y (a 0) (b 0)
    set T := matrix_kronecker_power k Y (Fin.tail a) (Fin.tail b)
    set u := (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0)
    set v := (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b)
    have hu : ‖u‖ ≤ 1 := identity_matrix_entry_norm_le_one _ _
    have boolean_component_weight : ‖v‖ ≤ 1 := identity_matrix_entry_norm_le_one _ _
    have analytic_approx_3 : ‖T‖ ≤ 1 := by
      have : T = (T - v) + v := by ring
      rw [this]
      exact (Padic.nonarchimedean _ _).trans (max_le (hT.trans hr) boolean_component_weight)
    have : x * T - u * v = (x - u) * T + u * (T - v) := by ring
    rw [this]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [norm_nonneg (x - u), norm_nonneg T]
    · rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg (T - v)]

lemma option_extend_entry_norm_bound {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℝ) (hr0 : 0 ≤ r) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖y a b - (1 : Matrix κ κ ℚ_[l]) a b‖ ≤ r) :
    ∀ p q, ‖matrix_add_unit_border y p q - (1 : Matrix (Option κ) (Option κ) ℚ_[l]) p q‖ ≤ r := by
  intro p q
  cases p <;> cases q
  · simp [matrix_add_unit_border, hr0]
  · simp [matrix_add_unit_border, hr0]
  · simp [matrix_add_unit_border, hr0]
  · simpa [matrix_add_unit_border, Matrix.one_apply] using hy _ _

end

def bilinear_pairing {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) (Z : Matrix (Fin n) (Fin n) R) : R :=
  ∑ P, ∑ Q, W P Q * Z P Q

def bilinear_pairing_linear_map {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R →ₗ[R] R where
  toFun := bilinear_pairing W
  map_add' Z Z' := by simp only [bilinear_pairing, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r Z := by
    simp only [bilinear_pairing, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring

section
variable {l : ℕ} [Fact l.Prime]

lemma padic_congruence_subgroup_transfer {n c : ℕ}
    (hc : ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
      (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
      ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
        (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0)
    {G : Type} [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l]) (i : ℚ_[l] →+* ℂ) (W : Fin n → Fin n → ℂ)
    (G₂ : Subgroup G) (s : G) (hG₂ : G₂.Normal)
    (hw : ∃ g ∈ G₂, bilinear_pairing W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0) :
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
      (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧
      ∀ g ∈ N, bilinear_pairing W ((ϱ (s * g₁ * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0 := by
  obtain ⟨g, hg, hz⟩ := hw
  letI : Module ℚ_[l] ℂ := Module.compHom ℂ i
  have P_holds_for_algebra_map : ∀ (a : ℚ_[l]) (z : ℂ), a • z = i a * z := fun a z => rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ_[l] ℂ,
      φ (bilinear_pairing W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz ((Module.forall_dual_apply_eq_zero_iff ℚ_[l] _).1 h)
  set a : Fin n → Fin n → ℚ_[l] := fun P Q => φ (W P Q) with ha
  have h_matrix_prop : ∀ Z : Matrix (Fin n) (Fin n) ℤ_[l],
      φ (bilinear_pairing W (Z.map (i.comp PadicInt.Coe.ringHom))) = ∑ P, ∑ Q, (Z P Q : ℚ_[l]) * a P Q := by
    intro Z
    simp only [bilinear_pairing, map_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.map_apply, mul_comm]
    have : (i.comp PadicInt.Coe.ringHom) (Z P Q) * W P Q = (Z P Q : ℚ_[l]) • W P Q := (P_holds_for_algebra_map _ _).symm
    rw [this, map_smul, smul_eq_mul]
  have h_one_le_nu : ‖(l : ℚ_[l])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P Q, ‖(l : ℚ_[l]) ^ K * a P Q‖ ≤ 1 := by
    set A : ℝ := ∑ P, ∑ Q, ‖a P Q‖ + 1 with ha_def_2
    have h_poly_coeff_nonneg : 0 ≤ ∑ P, ∑ Q, ‖a P Q‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hA : 0 < A := by rw [ha_def_2]; linarith
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hA) h_one_le_nu
    refine ⟨K, fun P Q => ?_⟩
    have h_succ_le_pow_two : ‖a P Q‖ ≤ A := by
      have h1 : ‖a P Q‖ ≤ ∑ Q', ‖a P Q'‖ :=
        Finset.single_le_sum (f := fun Q' => ‖a P Q'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ Q)
      have h2 : ∑ Q', ‖a P Q'‖ ≤ ∑ P', ∑ Q', ‖a P' Q'‖ :=
        Finset.single_le_sum (f := fun P' => ∑ Q', ‖a P' Q'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ P)
      rw [ha_def_2]; linarith
    rw [norm_mul, norm_pow]
    calc ‖(l : ℚ_[l])‖ ^ K * ‖a P Q‖ ≤ (1 / A) * A := mul_le_mul hK.le h_succ_le_pow_two (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  let cf : Fin n → Fin n → ℤ_[l] := fun P Q => ⟨(l : ℚ_[l]) ^ K * a P Q, hK P Q⟩
  let ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l] :=
    { toFun := fun Z => ∑ P, ∑ Q, Z P Q * cf P Q
      map_add' := fun Z Z' => by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Z => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hξ : ∀ Z, ((ξ Z : ℤ_[l]) : ℚ_[l]) =
      (l : ℚ_[l]) ^ K * φ (bilinear_pairing W (Z.map (i.comp PadicInt.Coe.ringHom))) := by
    intro Z
    rw [h_matrix_prop, Finset.mul_sum]
    show PadicInt.Coe.ringHom (∑ P, ∑ Q, Z P Q * cf P Q) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [map_mul]
    show (Z P Q : ℚ_[l]) * ((l : ℚ_[l]) ^ K * a P Q) = _
    ring
  have h_main_goal : (l : ℚ_[l]) ^ K ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have xi_ne_zero : ∀ Z, ξ Z ≠ 0 ↔ φ (bilinear_pairing W (Z.map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    intro Z
    constructor
    · intro h h'
      apply h
      have : ((ξ Z : ℤ_[l]) : ℚ_[l]) = 0 := by rw [hξ, h', mul_zero]
      exact Subtype.ext (this.trans PadicInt.coe_zero.symm)
    · intro h h'
      apply h
      have := hξ Z
      rw [h'] at this
      simp only [PadicInt.coe_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left h_main_goal
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := hc G ϱ ξ G₂ s hG₂ ⟨g, hg, (xi_ne_zero _).2 hφ⟩
  refine ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, fun g' hg' hΨ => ?_⟩
  exact (xi_ne_zero _).1 (reduction_coordinate_height_dichotomy g' hg') (by rw [hΨ, map_zero])

end

lemma vanishing_on_normal_subgroup_extends {n : ℕ} {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hadj : ∀ g (m : ℕ), 0 < m → ρ g ∈ Algebra.adjoin ℂ {ρ g ^ m}) (W : Fin n → Fin n → ℂ)
    (H : Subgroup G) [H.Normal] (hH : H.index ≠ 0) (x : G)
    (h0 : ∀ h ∈ H, bilinear_pairing W (ρ (x * h)) = 0) : ∀ g, bilinear_pairing W (ρ (x * g)) = 0 := by
  intro g
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ := bilinear_pairing_linear_map W ∘ₗ LinearMap.mulLeft ℂ (ρ x)
  have hΦ : ∀ Y, Φ Y = bilinear_pairing W (ρ x * Y) := fun Y => rfl
  have hm : 0 < H.index := Nat.pos_of_ne_zero hH
  have house_pow_le_pow_house : ∀ t : ℕ, Φ ((ρ g ^ H.index) ^ t) = 0 := by
    intro t
    rw [hΦ, ← map_pow, ← map_pow, ← map_mul]
    exact h0 _ (H.pow_mem (H.pow_index_mem g) t)
  have hmem := hadj g H.index hm
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp0⟩ := hmem
  have hp : Polynomial.aeval (ρ g ^ H.index) p = ρ g := hp0
  have : Φ (ρ g) = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range, map_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [map_smul, house_pow_le_pow_house, smul_zero]
  rwa [hΦ, ← map_mul] at this

section
variable (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ)

def option_extend_ring_hom (R : Type) [CommRing R] :
    Matrix κ κ R →* Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) R where
  toFun y := (matrix_kronecker_power D (matrix_add_unit_border y)).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  map_one' := by
    rw [matrix_add_unit_border_one, matrix_kronecker_power_one, Matrix.submatrix_one_equiv]
  map_mul' y z := by
    rw [matrix_add_unit_border_mul, matrix_kronecker_power_mul]
    exact (Matrix.submatrix_mul_equiv (matrix_kronecker_power D (matrix_add_unit_border y)) (matrix_kronecker_power D (matrix_add_unit_border z))
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm (Fintype.equivFin _).symm).symm

variable {κ D}

lemma determinant_map_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    (option_extend_ring_hom κ D R y).map f = option_extend_ring_hom κ D S (y.map f) := by
  simp only [option_extend_ring_hom, MonoidHom.coe_mk, OneHom.coe_mk, matrix_add_unit_border_map, matrix_kronecker_power_map, Matrix.submatrix_map]

lemma det_near_identity_bound {l : ℕ} [Fact l.Prime] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖(y - 1) a b‖ ≤ r) : ∀ P Q, ‖(option_extend_ring_hom κ D ℚ_[l] y - 1) P Q‖ ≤ r := by
  intro P Q
  have h1 : (1 : Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) ℚ_[l]) P Q =
      (1 : Matrix (Fin D → Option κ) (Fin D → Option κ) ℚ_[l]) ((Fintype.equivFin _).symm P)
        ((Fintype.equivFin _).symm Q) := by
    rw [← Matrix.submatrix_one_equiv (Fintype.equivFin (Fin D → Option κ)).symm]
    rfl
  rw [Matrix.sub_apply, h1]
  exact matrix_power_entry_norm_bound r hr0 hr1 _ (option_extend_entry_norm_bound r hr0 y (fun a b => by rw [← Matrix.sub_apply]; exact hy a b)) D _ _

end

theorem congruence_subgroup_existence (hD : E.congruence_subgroup_bound)
    (h_meet_step : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m →
        g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m}) :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
    (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
    (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
    (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
      (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧
      ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0 := by
  intro κ _ _ l _ d s
  obtain ⟨c, hc⟩ := hD (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have h_one_le_nu : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have h_nonneg_5 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have h_nu_bound_3 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h_one_le_nu
  have h_p_divides : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans h_nu_bound_3) (identity_matrix_entry_norm_le_one a b))
  let g_matrix_def : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, h_p_divides g a b⟩ : ℤ_[l])
  have h_z_nonneg : ∀ g, (g_matrix_def g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let rep_2 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := g_matrix_def
      map_one' := hinj (by
        show (g_matrix_def 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [h_z_nonneg, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (g_matrix_def (g * h)).map _ = (g_matrix_def g * g_matrix_def h).map _
        rw [h_z_nonneg, map_mul, Matrix.map_mul, h_z_nonneg, h_z_nonneg]) }
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ g, (rep_2 g).map PadicInt.Coe.ringHom = ϱ g := h_z_nonneg
  let bound_3 : G →* _ := (option_extend_ring_hom κ (s * d) ℤ_[l]).comp rep_2
  let h_radius_2 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp bound_3
  have h_ratio_2 : ∀ g, (bound_3 g).map PadicInt.Coe.ringHom = option_extend_ring_hom κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (option_extend_ring_hom κ (s * d) ℤ_[l] (rep_2 g)).map _ = _
    rw [determinant_map_ring_hom, one_point_weighted_sum_probabilistic_independence_bounds]
  have h_teichmuller_mem : ∀ g, h_radius_2 g = (option_extend_ring_hom κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (bound_3 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← h_ratio_2, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → h_radius_2 g ∈ Algebra.adjoin ℂ {h_radius_2 g ^ m} := by
    intro g m hm
    rw [h_teichmuller_mem]
    refine h_meet_step _ l i _ (det_near_identity_bound _ (by positivity) h_nu_bound_3 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((option_extend_ring_hom κ (s * d) ℚ_[l]).comp ϱ)
  have h_q_exists_6 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = bilinear_pairing W (h_radius_2 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := poly_degree_mv_eval (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [h_teichmuller_mem, determinant_map_ring_hom]
    refine h1.trans ?_
    simp only [bilinear_pairing]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [option_extend_ring_hom]
  have total_coeff_degree : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have derivative_support_uniqueness : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, h_w_le_truncation⟩ := h_q_exists_6 _ (total_coeff_degree S)
      have hFg : bilinear_pairing WF (h_radius_2 g) ≠ 0 := by
        rw [← h_w_le_truncation, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, h_scaled_bound_9, -, -, n_le_iterate⟩ := padic_congruence_subgroup_transfer hc bound_3 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have h_norm_bound_23 : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at h_scaled_bound_9
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨centralizer_adjoin_approximation, subgroup_le⟩ := h_q_exists_6 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, bilinear_pairing centralizer_adjoin_approximation (h_radius_2 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := vanishing_on_normal_subgroup_extends h_radius_2 hadj centralizer_adjoin_approximation N h_norm_bound_23 (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← subgroup_le] at this
        exact hg' this
      obtain ⟨h, hh, kernel_nonzero⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | mem_filter_2
      · rwa [subgroup_le]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [h_w_le_truncation]
          exact n_le_iterate h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' mem_filter_2
  obtain ⟨log2_color_count, hgs⟩ := derivative_support_uniqueness Finset.univ
  obtain ⟨WF, h_w_le_truncation⟩ := h_q_exists_6 _ (total_coeff_degree Finset.univ)
  haveI := hG₂
  have h_d0_property : ∃ h₀ ∈ G₂, bilinear_pairing WF (h_radius_2 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := vanishing_on_normal_subgroup_extends h_radius_2 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * log2_color_count)
    rw [mul_inv_cancel_left, ← h_w_le_truncation, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := padic_congruence_subgroup_transfer hc bound_3 i WF G₂ g₀ hG₂ h_d0_property
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg h_j_bound_2
    apply h5 g hg
    intro P Q'
    have box_extension_bound := det_near_identity_bound (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) h_one_le_nu)
      (ϱ g) (fun a b => (h_j_bound_2 a b).le) P Q'
    have hcoe : (((bound_3 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (option_extend_ring_hom κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← h_ratio_2]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((bound_3 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact box_extension_bound
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [h_w_le_truncation]
      exact reduction_coordinate_height_dichotomy g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)

theorem bounded_index_subgroup_existence_under_hypothesis (hN : gaussian_lipschitz_bound) : bounded_index_subgroup_existence :=
  congruence_subgroup_existence E.E_frobenius_height_conjectures (fun n l _ i g hg hu m hm =>
    (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm)

theorem bounded_index_subgroup_existence_unconditional : bounded_index_subgroup_existence := bounded_index_subgroup_existence_under_hypothesis matrix_approximation_property_unconditional
