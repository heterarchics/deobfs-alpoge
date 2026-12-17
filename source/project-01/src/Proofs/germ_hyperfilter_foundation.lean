import Proofs.homogeneous_polynomial_grading
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial E291425
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

abbrev germ_filter : Filter ℕ := hyperfilter ℕ
def germ_rep {X : Type} (a : Germ germ_filter X) : ℕ → X := Quotient.out a
section
variable {X : Type}
theorem germ_rep_coe_eq_id (a : Germ germ_filter X) : ((germ_rep a : ℕ → X) : Germ germ_filter X) = a := Quotient.out_eq' a
theorem germ_rep_agrees_ae (f : ℕ → X) : ∀ᶠ n in germ_filter, germ_rep (f : Germ germ_filter X) n = f n := Germ.coe_eq.1 (germ_rep_coe_eq_id _)
theorem germ_eq_iff_ae_rep_eq {a b : Germ germ_filter X} : a = b ↔ ∀ᶠ n in germ_filter, germ_rep a n = germ_rep b n :=
  ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h => (germ_rep_coe_eq_id a).symm.trans ((Germ.coe_eq.2 h).trans (germ_rep_coe_eq_id b))⟩
theorem germ_filter_cofinite (c : ℕ) : ∀ᶠ n in germ_filter, c ≤ n := (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (eventually_ge_atTop c)
theorem germ_filter_complement {p : ℕ → Prop} (h : ¬ ∀ᶠ n in germ_filter, p n) : ∀ᶠ n in germ_filter, ¬ p n := Ultrafilter.eventually_not.2 h
theorem ev_const {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in germ_filter, m n ≤ b) : ∃ e ≤ b, ∀ᶠ n in germ_filter, m n = e := by
  obtain ⟨e, h1, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) (P := fun e n => m n = e)
    (Set.finite_Iic b)).1 (h.mono fun n h => ⟨_, h, rfl⟩)
  exact ⟨e, h1, h2⟩
theorem germ_forall_swap {p : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in germ_filter, p n (x n)) : ∀ᶠ n in germ_filter, ∀ x, p n x := by
  by_contra e
  obtain ⟨x, hx⟩ := ((germ_filter_complement e).mono fun _ => not_forall.1).choice
  obtain ⟨n, a, b⟩ := (hx.and (h x)).exists
  exact a b
def to_int_finsupp {τ : Type} (n : ℕ) (y : τ → Germ germ_filter X) : τ → X := fun i => germ_rep (y i) n
theorem germ_finite_surjective {τ : Type} [Finite τ] (x : ℕ → τ → X) : ∃ y : τ → Germ germ_filter X, ∀ᶠ n in germ_filter, to_int_finsupp n y = x n :=
  ⟨fun i => (fun n => x n i : ℕ → X), (eventually_all.2 fun i => germ_rep_agrees_ae fun n => x n i).mono fun _ => _root_.funext⟩
theorem germ_finite_forall_swap {τ : Type} [Finite τ] {p : ℕ → (τ → X) → Prop} (h : ∀ y : τ → Germ germ_filter X, ∀ᶠ n in germ_filter, p n (to_int_finsupp n y)) :
    ∀ᶠ n in germ_filter, ∀ x, p n x := germ_forall_swap fun x => (germ_finite_surjective x).elim fun y e => (e.and (h y)).mono fun _ a => a.1 ▸ a.2
end

variable {K τ τ' : Type} [Field K]
abbrev block_map (K : Type) [Field K] : (ℕ → K) →+* Germ germ_filter K := Germ.coeRingHom germ_filter
abbrev germ_algebra_approximation_germ_main (K : Type) [Field K] : Algebra K (Germ germ_filter K) := ((block_map K).comp (Pi.constRingHom ℕ K)).toAlgebra
instance [CharZero K] : CharZero (Germ germ_filter K) := ((block_map K).comp (Pi.constRingHom ℕ K)).charZero_iff
  (RingHom.injective _) |>.1 inferInstance
instance [IsAlgClosed K] : IsAlgClosed (Germ germ_filter K) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := block_map K) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => K) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨block_map K x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from _root_.funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => K) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
theorem germ_eq_seq_eventually_eq {a : Germ germ_filter K} {f : ℕ → K} (h : a = f) : ∀ᶠ n in germ_filter, germ_rep a n = f n := h ▸ germ_rep_agrees_ae f
theorem germ_zero_eventually_zero : ∀ᶠ n in germ_filter, germ_rep (0 : Germ germ_filter K) n = 0 := germ_rep_agrees_ae fun _ => 0
theorem germ_one_eventually_one : ∀ᶠ n in germ_filter, germ_rep (1 : Germ germ_filter K) n = 1 := germ_rep_agrees_ae fun _ => 1
theorem germ_add_eventually_add (a b : Germ germ_filter K) : ∀ᶠ n in germ_filter, germ_rep (a + b) n = germ_rep a n + germ_rep b n :=
  germ_eq_seq_eventually_eq (f := germ_rep a + germ_rep b) (by rw [Germ.coe_add, germ_rep_coe_eq_id, germ_rep_coe_eq_id])
theorem germ_mul_eventually_mul (a b : Germ germ_filter K) : ∀ᶠ n in germ_filter, germ_rep (a * b) n = germ_rep a n * germ_rep b n :=
  germ_eq_seq_eventually_eq (f := germ_rep a * germ_rep b) (by rw [Germ.coe_mul, germ_rep_coe_eq_id, germ_rep_coe_eq_id])
theorem germ_neg_eventually_neg (a : Germ germ_filter K) : ∀ᶠ n in germ_filter, germ_rep (-a) n = -germ_rep a n := germ_eq_seq_eventually_eq (f := -germ_rep a) (by rw [Germ.coe_neg, germ_rep_coe_eq_id])
theorem germ_inv_eventually_inv (a : Germ germ_filter K) : ∀ᶠ n in germ_filter, germ_rep a⁻¹ n = (germ_rep a n)⁻¹ := germ_eq_seq_eventually_eq (f := (germ_rep a)⁻¹) (by rw [Germ.coe_inv, germ_rep_coe_eq_id])
theorem germ_div_eventually_div (a b : Germ germ_filter K) : ∀ᶠ n in germ_filter, germ_rep (a / b) n = germ_rep a n / germ_rep b n :=
  germ_eq_seq_eventually_eq (f := germ_rep a / germ_rep b) (by rw [Germ.coe_div, germ_rep_coe_eq_id, germ_rep_coe_eq_id])
theorem germ_eq_zero_iff_eventually_zero_approximation_germ_main {a : Germ germ_filter K} : a = 0 ↔ ∀ᶠ n in germ_filter, germ_rep a n = 0 :=
  ⟨fun h => h ▸ germ_zero_eventually_zero, fun h => (germ_rep_coe_eq_id a).symm.trans (Germ.coe_eq.2 h)⟩
theorem germ_ne_zero_eventually_ne_zero {a : Germ germ_filter K} (h : a ≠ 0) : ∀ᶠ n in germ_filter, germ_rep a n ≠ 0 := germ_filter_complement (mt germ_eq_zero_iff_eventually_zero_approximation_germ_main.2 h)
theorem vector_x_one_ne_zero {y : τ → Germ germ_filter K} (h : y ≠ 0) : ∀ᶠ n in germ_filter, to_int_finsupp n y ≠ 0 :=
  (Function.ne_iff.1 h).elim fun i hi => (germ_ne_zero_eventually_ne_zero hi).mono fun _ a => Function.ne_iff.2 ⟨i, a⟩
def subfield_of_germs (E : ℕ → Subfield K) : Subfield (Germ germ_filter K) where
  carrier := {a | ∀ᶠ n in germ_filter, germ_rep a n ∈ E n}
  mul_mem' {a b} h h' := by filter_upwards [h, h', germ_mul_eventually_mul a b] with n x y z using z ▸ mul_mem x y
  one_mem' := germ_one_eventually_one.mono fun _ h => by rw [h]; exact one_mem _
  add_mem' {a b} h h' := by filter_upwards [h, h', germ_add_eventually_add a b] with n x y z using z ▸ add_mem x y
  zero_mem' := germ_zero_eventually_zero.mono fun _ h => by rw [h]; exact zero_mem _
  neg_mem' {a} h := by filter_upwards [h, germ_neg_eventually_neg a] with n x z using z ▸ neg_mem x
  inv_mem' a h := by filter_upwards [h, germ_inv_eventually_inv a] with n x z using z ▸ inv_mem x

def swap_sum_components (n : ℕ) (A : MvPolynomial τ (Germ germ_filter K)) : MvPolynomial τ K := ∑ α ∈ A.support, monomial α (germ_rep (A.coeff α) n)
variable {A B : MvPolynomial τ (Germ germ_filter K)}
open Classical in
theorem eval_germ_poly_coeff (n : ℕ) (α : τ →₀ ℕ) : (swap_sum_components n A).coeff α = if α ∈ A.support then germ_rep (A.coeff α) n else 0 := by
  simp only [swap_sum_components, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
theorem eval_germ_poly_coeff_eventually : ∀ᶠ n in germ_filter, ∀ (A : MvPolynomial τ (Germ germ_filter K)) α, (swap_sum_components n A).coeff α = germ_rep (A.coeff α) n :=
  (germ_zero_eventually_zero (K := K)).mono fun n h A α => by
    rw [eval_germ_poly_coeff]
    split_ifs with e
    exacts [rfl, by rw [notMem_support_iff.1 e, h]]
theorem eval_germ_poly_coeff_nonzero_implies {n : ℕ} {α : τ →₀ ℕ} (h : (swap_sum_components n A).coeff α ≠ 0) : A.coeff α ≠ 0 := fun e =>
  h (by rw [eval_germ_poly_coeff, if_neg (notMem_support_iff.2 e)])
theorem trunc_preserves_weighted_homogeneity {M : Type} [AddCommMonoid M] {w : τ → M} {e : M} (h : A.IsWeightedHomogeneous w e) (n : ℕ) :
    (swap_sum_components n A).IsWeightedHomogeneous w e := fun _ a => h (eval_germ_poly_coeff_nonzero_implies a)
theorem trunc_preserves_homogeneity {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (swap_sum_components n A).IsHomogeneous e := trunc_preserves_weighted_homogeneity h n
theorem trunc_preserves_support_eventually (A : MvPolynomial τ (Germ germ_filter K)) : ∀ᶠ n in germ_filter, (swap_sum_components n A).support = A.support := by
  filter_upwards [eval_germ_poly_coeff_eventually (τ := τ) (K := K), (eventually_all_finset A.support).2 fun α h => germ_ne_zero_eventually_ne_zero (mem_support_iff.1 h)]
    with n a b
  exact Finset.ext fun α => ⟨fun h => mem_support_iff.2 (eval_germ_poly_coeff_nonzero_implies (mem_support_iff.1 h)),
    fun h => mem_support_iff.2 ((a A α).trans_ne (b α h))⟩
theorem trunc_preserves_total_degree_eventually (A : MvPolynomial τ (Germ germ_filter K)) : ∀ᶠ n in germ_filter, (swap_sum_components n A).totalDegree = A.totalDegree :=
  (trunc_preserves_support_eventually A).mono fun _ h => by rw [totalDegree, h, totalDegree]
theorem eventually_homogeneous_implies_homogeneous {e : ℕ} (h : ∀ᶠ n in germ_filter, (swap_sum_components n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (h.and (trunc_preserves_support_eventually A)).exists.elim fun _ a _ b => a.1 (mem_support_iff.1 (a.2.ge (mem_support_iff.2 b)))
theorem eq_iff_eventually_trunc_eq : A = B ↔ ∀ᶠ n in germ_filter, swap_sum_components n A = swap_sum_components n B := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  MvPolynomial.ext _ _ fun α => germ_eq_iff_ae_rep_eq.2 ((h.and eval_germ_poly_coeff_eventually).mono fun _ a => by rw [← a.2, ← a.2, a.1])⟩
theorem trunc_zero_is_zero_approximation_germ_main (n : ℕ) : swap_sum_components n (0 : MvPolynomial τ (Germ germ_filter K)) = 0 := by simp [swap_sum_components]
theorem nonzero_trunc_eventually_nonzero (h : A ≠ 0) : ∀ᶠ n in germ_filter, swap_sum_components n A ≠ 0 := germ_filter_complement fun e => h (eq_iff_eventually_trunc_eq.2 (e.mono fun n a => a.trans (trunc_zero_is_zero_approximation_germ_main n).symm))
theorem trunc_preserves_property_eventually (h : complex_structure_matrix A) : ∀ᶠ n in germ_filter, complex_structure_matrix (swap_sum_components n A) :=
  (nonzero_trunc_eventually_nonzero h.1).mono fun n a => (complex_structure_matrix.is_nonzero_homogeneous_intro (trunc_preserves_homogeneity h.2 n) a).1
theorem trunc_commutes_with_map_from_nat_poly (P : MvPolynomial τ (ℕ → K)) : ∀ᶠ n in germ_filter, swap_sum_components n (map (block_map K) P) = map (Pi.evalRingHom (fun _ => K) n) P := by
  filter_upwards [eval_germ_poly_coeff_eventually (τ := τ) (K := K), (eventually_all_finset P.support).2 fun α _ => germ_rep_agrees_ae (P.coeff α),
    germ_zero_eventually_zero (K := K)] with n a b c
  ext α
  rw [a, coeff_map, coeff_map]
  by_cases e : α ∈ P.support
  exacts [b α e, by rw [notMem_support_iff.1 e, map_zero, c, map_zero]]
theorem germ_poly_is_map_of_nat_poly (A : MvPolynomial τ (Germ germ_filter K)) : ∃ P, map (block_map K) P = A := map_surjective _ Quot.mk_surjective A
theorem trunc_of_const_poly_is_self (P : MvPolynomial τ K) : ∀ᶠ n in germ_filter, swap_sum_components n (map ((block_map K).comp (Pi.constRingHom ℕ K)) P) = P :=
  (trunc_commutes_with_map_from_nat_poly (map (Pi.constRingHom ℕ K) P)).mono fun _ h => by rw [← map_map, h, map_map]; exact map_id P
theorem trunc_commutes_with_bind1 [Finite τ] (F : τ → MvPolynomial τ' (Germ germ_filter K)) (A : MvPolynomial τ (Germ germ_filter K)) :
    ∀ᶠ n in germ_filter, swap_sum_components n (bind₁ F A) = bind₁ (fun i => swap_sum_components n (F i)) (swap_sum_components n A) := by
  obtain ⟨A, rfl⟩ := germ_poly_is_map_of_nat_poly A
  choose G e using fun i => germ_poly_is_map_of_nat_poly (F i)
  obtain rfl := _root_.funext e
  filter_upwards [trunc_commutes_with_map_from_nat_poly A, trunc_commutes_with_map_from_nat_poly (bind₁ G A), eventually_all.2 fun i => trunc_commutes_with_map_from_nat_poly (G i)] with n a b c
  rw [← map_bind₁, a, b, map_bind₁, _root_.funext c]
theorem trunc_preserves_addition (A B : MvPolynomial τ (Germ germ_filter K)) : ∀ᶠ n in germ_filter, swap_sum_components n (A + B) = swap_sum_components n A + swap_sum_components n B := by
  obtain ⟨A, rfl⟩ := germ_poly_is_map_of_nat_poly A
  obtain ⟨B, rfl⟩ := germ_poly_is_map_of_nat_poly B
  filter_upwards [trunc_commutes_with_map_from_nat_poly A, trunc_commutes_with_map_from_nat_poly B, trunc_commutes_with_map_from_nat_poly (A + B)] with n a b c
  rw [← map_add, a, b, c, map_add]
theorem trunc_preserves_multiplication (A B : MvPolynomial τ (Germ germ_filter K)) : ∀ᶠ n in germ_filter, swap_sum_components n (A * B) = swap_sum_components n A * swap_sum_components n B := by
  obtain ⟨A, rfl⟩ := germ_poly_is_map_of_nat_poly A
  obtain ⟨B, rfl⟩ := germ_poly_is_map_of_nat_poly B
  filter_upwards [trunc_commutes_with_map_from_nat_poly A, trunc_commutes_with_map_from_nat_poly B, trunc_commutes_with_map_from_nat_poly (A * B)] with n a b c
  rw [← map_mul, a, b, c, map_mul]
theorem trunc_of_constant_germ (c : Germ germ_filter K) : ∀ᶠ n in germ_filter, swap_sum_components n (C c : MvPolynomial τ _) = C (germ_rep c n) :=
  (trunc_commutes_with_map_from_nat_poly (C (germ_rep c) : MvPolynomial τ _)).mono fun _ h => by
    rw [map_C, map_C, show block_map K (germ_rep c) = c from germ_rep_coe_eq_id c] at h; exact h
theorem germ_trunc_preserves_variable (i : τ) : ∀ᶠ n in germ_filter, swap_sum_components n (X i : MvPolynomial τ (Germ germ_filter K)) = X i :=
  (trunc_commutes_with_map_from_nat_poly (X i : MvPolynomial τ (ℕ → K))).mono fun _ h => by rwa [map_X, map_X] at h
theorem germ_trunc_commutes_with_formal_derivative (i : τ) (A : MvPolynomial τ (Germ germ_filter K)) : ∀ᶠ n in germ_filter, swap_sum_components n (pderiv i A) = pderiv i (swap_sum_components n A) := by
  obtain ⟨A, rfl⟩ := germ_poly_is_map_of_nat_poly A
  filter_upwards [trunc_commutes_with_map_from_nat_poly A, trunc_commutes_with_map_from_nat_poly (pderiv i A)] with n a b
  rw [pderiv_map, a, b, pderiv_map]
theorem germ_trunc_commutes_with_eval (y : τ → Germ germ_filter K) (A : MvPolynomial τ (Germ germ_filter K)) :
    ∀ᶠ n in germ_filter, germ_rep (eval y A) n = eval (to_int_finsupp n y) (swap_sum_components n A) := by
  obtain ⟨A, rfl⟩ := germ_poly_is_map_of_nat_poly A
  filter_upwards [trunc_commutes_with_map_from_nat_poly A, germ_eq_seq_eventually_eq (a := eval y (map (block_map K) A)) (f := eval (fun i => germ_rep (y i)) A) (by
    refine Eq.trans ?_ (eval₂_comp (block_map K) (fun i => germ_rep (y i)) A).symm
    rw [eval_map]
    exact congrArg (eval₂ _ · A) (_root_.funext fun i => (germ_rep_coe_eq_id (y i)).symm))] with n a b
  rw [a, b, eval_map]
  exact eval₂_comp (Pi.evalRingHom (fun _ => K) n) _ A
theorem eval_zero_iff_homogeneous {y : τ → Germ germ_filter K} : eval y A = 0 ↔ ∀ᶠ n in germ_filter, eval (to_int_finsupp n y) (swap_sum_components n A) = 0 :=
  germ_eq_zero_iff_eventually_zero_approximation_germ_main.trans (eventually_congr ((germ_trunc_commutes_with_eval y A).mono fun _ h => by rw [h]))

variable [Finite τ]
theorem germ_bounded_degree_lift (P : ℕ → MvPolynomial τ K) {b : ℕ} (h : ∀ᶠ n in germ_filter, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in germ_filter, swap_sum_components n A = P n := by
  classical
  refine ⟨_, ((trunc_commutes_with_map_from_nat_poly (∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset,
    monomial α fun n => (P n).coeff α)).and h).mono fun n a => a.1.trans (MvPolynomial.ext _ _ fun α => ?_)⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with e
  · rfl
  · exact (map_zero _).trans (notMem_support_iff.1 fun q => e ((Set.Finite.mem_toFinset _).2
      ((le_totalDegree q).trans a.2))).symm
theorem germ_divisibility_iff_trunc_divisibility : A ∣ B ↔ ∀ᶠ n in germ_filter, swap_sum_components n A ∣ swap_sum_components n B := by
  refine ⟨fun ⟨c, h⟩ => (trunc_preserves_multiplication A c).mono fun n a => ⟨_, h ▸ a⟩, fun h => ?_⟩
  rcases eq_or_ne B 0 with rfl | b
  · exact dvd_zero A
  obtain ⟨c, hc⟩ := h.choice
  obtain ⟨c', e⟩ := germ_bounded_degree_lift c (b := B.totalDegree) (by
    filter_upwards [hc, nonzero_trunc_eventually_nonzero b, trunc_preserves_total_degree_eventually B] with n x y z
    exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
  exact ⟨c', eq_iff_eventually_trunc_eq.2 (by filter_upwards [hc, e, trunc_preserves_multiplication A c'] with n x y z using by rw [z, y, x])⟩
theorem germ_is_unit_iff_trunc_is_unit : IsUnit A ↔ ∀ᶠ n in germ_filter, IsUnit (swap_sum_components n A) := by
  rw [isUnit_iff_dvd_one, germ_divisibility_iff_trunc_divisibility]
  exact eventually_congr ((trunc_of_const_poly_is_self (1 : MvPolynomial τ K)).mono fun _ h => by
    rw [map_one] at h; rw [h, isUnit_iff_dvd_one])
theorem germ_prime_iff_trunc_prime : Prime A ↔ ∀ᶠ n in germ_filter, Prime (swap_sum_components n A) := by
  simp only [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun h => ?_, fun h => ⟨fun u => ((germ_is_unit_iff_trunc_is_unit.1 u).and h).exists.elim fun _ a => a.2.not_isUnit a.1,
    fun b c e => ?_⟩⟩
  · filter_upwards [germ_filter_complement (mt germ_is_unit_iff_trunc_is_unit.2 h.not_isUnit), germ_forall_swap (p := fun n (x : _ × _) => swap_sum_components n A = x.1 * x.2 →
      IsUnit x.1 ∨ IsUnit x.2) fun x => by
        by_cases e : ∀ᶠ n in germ_filter, swap_sum_components n A = (x n).1 * (x n).2
        · obtain ⟨b, hb⟩ := germ_bounded_degree_lift (fun n => (x n).1) (b := A.totalDegree) (by
            filter_upwards [e, nonzero_trunc_eventually_nonzero h.ne_zero, trunc_preserves_total_degree_eventually A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro _ x.symm) y)
          obtain ⟨c, hc⟩ := germ_bounded_degree_lift (fun n => (x n).2) (b := A.totalDegree) (by
            filter_upwards [e, nonzero_trunc_eventually_nonzero h.ne_zero, trunc_preserves_total_degree_eventually A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
          rcases h.isUnit_or_isUnit (eq_iff_eventually_trunc_eq.2 (by
            filter_upwards [e, hb, hc, trunc_preserves_multiplication b c] with n x y z w using by rw [w, y, z, x])) with u | u
          exacts [((germ_is_unit_iff_trunc_is_unit.1 u).and hb).mono fun _ a _ => .inl (a.2 ▸ a.1),
            ((germ_is_unit_iff_trunc_is_unit.1 u).and hc).mono fun _ a _ => .inr (a.2 ▸ a.1)]
        · exact (germ_filter_complement e).mono fun _ a b => (a b).elim] with n a b
    exact ⟨a, fun x y => b (x, y)⟩
  · exact (Ultrafilter.eventually_or.1 ((h.and (trunc_preserves_multiplication b c)).mono fun _ a => a.1.isUnit_or_isUnit (e ▸ a.2))).imp
      germ_is_unit_iff_trunc_is_unit.2 germ_is_unit_iff_trunc_is_unit.2

theorem transfer [IsAlgClosed K] {Z : Set (MvPolynomial τ K)} {H : MvPolynomial τ K}
    (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y H = 0) {L : Type} [Field L] [Algebra K L] (y : τ → L)
    (hy : ∀ G ∈ Z, aeval y G = 0) : aeval y H = 0 := by
  obtain ⟨n, hn⟩ : H ∈ (Ideal.span Z).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x fun G e => hx G (Ideal.subset_span e)
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval y : MvPolynomial τ K →ₐ[K] L))).2 hy hn))

end
end height_chain_conjectures.approximation_germ_main
