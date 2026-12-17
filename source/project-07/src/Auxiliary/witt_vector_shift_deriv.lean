module
public import Auxiliary.witt_vector_map_ev
public import Auxiliary.derivation_support_lexicographic
public import Auxiliary.teichmuller_ghost_coefficients

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace shift_map_rank_additivity

theorem witt_vector_map_composition_weight_filtered_shift_deriv_2 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem witt_vector_map_identity_weight_filtered_shift_deriv_2 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem shift_coeff_zero (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := ev_map_commute φ (fun i' => WittVector.map Polynomial.C (teichm_ller_lift p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (teichm_ller_lift p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = teichm_ller_lift p k := by
    funext i'
    rw [map_add, witt_vector_map_composition_weight_filtered_shift_deriv_2, witt_vector_map_identity_weight_filtered_shift_deriv_2]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, ev_teichmuller_id] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end shift_map_rank_additivity

theorem constant_coeff_eq_eval (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := ev_map_commute ψ (fun i => card_le_pow_self p k _ (z i) + teichm_ller_lift p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (card_le_pow_self p k _ (z i) + teichm_ller_lift p k i)) = z := by
    funext i
    rw [map_add, map_coe_WittVector]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (teichm_ller_lift p k i) = 0 := by
      ext j; simp [teichm_ller_lift, ψ]
    rw [this, add_zero]
    exact shift_map_rank_additivity.witt_vector_map_identity_weight_filtered_shift_deriv_2 _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem trans_is_shift_compatible (z : Fin n → WittVector p k) : pairwise_orthogonality (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, ev_map_commute]
    conv_rhs => rw [trans, ev_map_commute]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (teichm_ller_lift p k i')) =
        WittVector.map Polynomial.C (card_le_pow_self p k _ (z i') + teichm_ller_lift p k i') := by
      rw [shift_map_rank_additivity.witt_vector_map_composition_weight_filtered_shift_deriv_2, ← map_ev_ghostComponent (k := k) (fun i => card_le_pow_self p k _ (z i) + teichm_ller_lift p k i) i',
        shift_map_rank_additivity.witt_vector_map_composition_weight_filtered_shift_deriv_2]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (teichm_ller_lift p k i') =
        WittVector.map Polynomial.C (teichm_ller_lift p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, map_ev_ghostComponent]
    have h3 : WittVector.map Polynomial.C (card_le_pow_self p k (MvPolynomial (V n) k) (z i')) =
        card_le_pow_self p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [card_le_pow_self, card_le_pow_self, shift_map_rank_additivity.witt_vector_map_composition_weight_filtered_shift_deriv_2]; congr 1
    rw [map_add, map_add, h1, map_coe_WittVector, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem trans_satisfies_property (z : Fin n → WittVector p k) : derivation_on_polynomial_ring pair_to_nat_index (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | pair_to_nat_index u < pair_to_nat_index ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, pair_to_nat_index ((i, l) : V n) < pair_to_nat_index ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [pair_to_nat_index]; nlinarith
  have hc : ∀ l, (card_le_pow_self p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [card_le_pow_self, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (teichm_ller_lift p k i).coeff l ∈ A := fun l hl => by
    simp only [teichm_ller_lift, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have h_apply_2 := witt_vector_add_coeff_subring A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (card_le_pow_self p k _ (z i) + teichm_ller_lift p k i).coeff j := by
    simp [trans, ev_X_eq_coeff]
  rw [e]
  have hX : (teichm_ller_lift p k i).coeff j = X (i, j) := by simp [teichm_ller_lift]
  have e2 : (card_le_pow_self p k _ (z i) + teichm_ller_lift p k i).coeff j - X (i, j) =
      ((card_le_pow_self p k _ (z i) + teichm_ller_lift p k i).coeff j - (card_le_pow_self p k _ (z i)).coeff j - (teichm_ller_lift p k i).coeff j) +
        (card_le_pow_self p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem h_apply_2 (hc j)

namespace shift_map_rank_additivity

theorem shift_X_coeff_decomposition (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (teichm_ller_lift p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, ev_X_eq_coeff]

theorem map_C_coeff_is_C (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (teichm_ller_lift p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [teichm_ller_lift]

theorem teichmuller_coeff_supported_weight_filtered_shift_deriv_2 (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem support_function_set (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | pair_to_nat_index u ≤ pair_to_nat_index v} := by
  obtain ⟨i', j⟩ := v
  rw [shift_X_coeff_decomposition]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | pair_to_nat_index u < pair_to_nat_index ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have h_teichmuller_lift : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have coeff_in_supported : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, pair_to_nat_index ((i', l) : V n) < pair_to_nat_index ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [pair_to_nat_index]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (teichm_ller_lift p k i')).coeff l ∈ B := by
      intro l hl; apply h_teichmuller_lift; intro a
      rw [map_C_coeff_is_C, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => h_teichmuller_lift _ fun a => teichmuller_coeff_supported_weight_filtered_shift_deriv_2 s l a
    have h_apply_2 := coeff_in_supported _ (witt_vector_add_coeff_subring B j ha hb) a
    have hmono : supported k s ≤ supported k {u | pair_to_nat_index u ≤ pair_to_nat_index ((i', j) : V n)} :=
      supported_mono fun u (hu : pair_to_nat_index u < _) => show pair_to_nat_index u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (teichm_ller_lift p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using h_apply_2)) ?_)
      (teichmuller_coeff_supported_weight_filtered_shift_deriv_2 _ j a)
    rw [map_C_coeff_is_C, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show pair_to_nat_index _ ≤ pair_to_nat_index _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, map_C_coeff_is_C, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show pair_to_nat_index _ ≤ pair_to_nat_index _ from le_rfl), Subalgebra.zero_mem _]

end shift_map_rank_additivity

namespace shift_map_rank_additivity

def weight_filtered_subring (σ : Type*) (w : σ → ℕ) : step_function_structure_entropy_decomposition_determinant (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [weighted_grading_homomorphism.constant_poly_support_is_zero hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem weight_filtered_mem_iff {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (weight_filtered_subring σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl

theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (weight_value p) c + a = weight_value p v := by
  let Φ := weight_filtered_subring (k := k) (V n) (weight_value p)
  have hx : coeff_in_filter_scaled Φ 1 v.2 (WittVector.map Polynomial.C (teichm_ller_lift p k v.1)) := by
    intro j _
    rw [map_C_coeff_is_C, weight_filtered_mem_iff]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [weighted_grading_homomorphism.variable_poly_support_is_single hc, weighted_grading_homomorphism.finsupp_weight_single_weighted_grading_homomorphism_2]; simp [weight_value]
    · simp at hc
  have hy : coeff_in_filter_scaled Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply coeff_in_filter_scaled.witt_vector_predicate_teichmuller
      rw [weight_filtered_mem_iff]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [weighted_grading_homomorphism.constant_poly_support_is_zero hc]; simp
      · simp at hc
    · exact coeff_in_filter_scaled.zero_2
  have := (hx.add hy) v.2 le_rfl
  rw [← shift_X_coeff_decomposition, weight_filtered_mem_iff] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

def shift_deriv (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shift_coeff_zero, smul_eq_mul]
    ring

theorem shift_deriv_apply (i : Fin n) (P : MvPolynomial (V n) k) :
    shift_deriv (p := p) i P = (shift p k i P).coeff 1 := rfl

end shift_map_rank_additivity

theorem shift_weight_compatibility [CharP k p] [PerfectRing k p] :
    good_shift_structure (weight_value p) (pair_to_nat_index (n := n)) (fun i => shift p k i) where
  weight_positive v := pow_pos (Fact.out : p.Prime).pos _
  rank_injective_circuit_complexity_encoding := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := shift_map_rank_additivity.shift_coeff_zero i P
  hom i v a := shift_map_rank_additivity.hom i v a
  supp i v a := shift_map_rank_additivity.support_function_set i v a
  ker F hF := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    apply all_derivatives_zero_implies_reducible (p := p) _ hF
    rintro ⟨i, j⟩
    refine kernel_implies_partial_derivatives_zero i (shift_map_rank_additivity.shift_deriv (p := p) i) ?_ ?_ ?_ (cubic_diophantine_bound_for_helper_fn i) j
    · intro v boolean_component_weight
      rw [shift_map_rank_additivity.shift_deriv_apply, shift_map_rank_additivity.shift_X_coeff_decomposition]
      simp [boolean_component_weight]
    · rw [shift_map_rank_additivity.shift_deriv_apply, shift_map_rank_additivity.shift_X_coeff_decomposition]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := teichmuller_linear_coeff_sum_zero_S (teichm_ller_lift p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [shift_map_rank_additivity.shift_deriv_apply, shift_map_rank_additivity.shift_X_coeff_decomposition]
      simp [teichm_ller_lift]

end valuation_weight_filtration
