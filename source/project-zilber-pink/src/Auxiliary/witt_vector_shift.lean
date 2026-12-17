module
public import Auxiliary.witt_vector_map_commutes
public import Auxiliary.supported_poly_derivations
public import Auxiliary.witt_vector_ghost_components

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace shift_map_rank_additivity

theorem witt_vector_map_composition_weight_filtered_shift_deriv_3 {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp [WittVector.map_coeff]
theorem witt_vector_map_identity_weight_filtered_shift_deriv_3 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [WittVector.map_coeff, hf]
theorem shift_coeff_zero_eq_self (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    show ((shift p k i) (algebraMap k _ c)).coeff 0 = algebraMap k _ c
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, Polynomial.mul_coeff_zero, hP]
    congr 1
    rw [show shift p k i (X v) = _ from ev_coeff _ v]
    split_ifs
    · rw [Polynomial.coeff_zero_eq_eval_zero, teichmuller_ghost_coefficients.coeff_eval_zero_eq_witt_coeff]; simp [teichm_ller_lift]
    · simp [teichm_ller_lift, WittVector.map_coeff]
end shift_map_rank_additivity

theorem constant_coeff_trans_eq_eval (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  have hu : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (teichm_ller_lift p k i) = 0 := by
    intro i; ext j; simp [teichm_ller_lift, WittVector.map_coeff]
  have hc : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (ring_hom_agreement_on_vanishing_elements p k (MvPolynomial (V n) k) (z i)) = z i := by
    intro i
    rw [valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, shift_map_rank_additivity.witt_vector_map_composition_weight_filtered_shift_deriv_3]
    exact shift_map_rank_additivity.witt_vector_map_identity_weight_filtered_shift_deriv_3 _ (fun x => by simp) _
  have key : (constantCoeff : MvPolynomial (V n) k →+* k).comp
      (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) =
      (ev k z : MvPolynomial (V n) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show constantCoeff (trans z (C c)) = ev k z (C c)
      simp [MvPolynomial.algHom_C]
    · intro v
      show constantCoeff (trans z (X v)) = ev k z (X v)
      simp only [valuation_weight_filtration.trans, ev_coeff]
      rw [← WittVector.map_coeff (constantCoeff : MvPolynomial (V n) k →+* k), map_add, hu, hc,
        add_zero]
  exact DFunLike.congr_fun key P
theorem trans_is_additive_morphism (z : Fin n → WittVector p k) : pairwise_orthogonality (fun i => shift p k i) (trans z) := by
  intro i P a
  show trans z ((shift p k i P).coeff a) = (shift p k i (trans z P)).coeff a
  have existence_special_eigenvector : ∀ i', WittVector.map
      ((Polynomial.mapAlgHom (trans z) :
          (MvPolynomial (V n) k)[X] →ₐ[k] (MvPolynomial (V n) k)[X]) :
        (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
      (WittVector.map Polynomial.C (teichm_ller_lift p k i') +
        if i' = i then WittVector.teichmuller p Polynomial.X else 0) =
      WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (ring_hom_agreement_on_vanishing_elements p k _ (z i') + teichm_ller_lift p k i') := by
    intro i'
    have h1 : ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X]).comp
        Polynomial.C =
        Polynomial.C.comp (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) :=
      RingHom.ext fun x => by simp [Polynomial.coe_mapAlgHom]
    have h2 : (Polynomial.C : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X]).comp
        (algebraMap k (MvPolynomial (V n) k)) = algebraMap k (MvPolynomial (V n) k)[X] :=
      RingHom.ext fun c => (Polynomial.algebraMap_apply c).symm
    have hT : WittVector.map (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k)
        (teichm_ller_lift p k i') = ring_hom_agreement_on_vanishing_elements p k _ (z i') + teichm_ller_lift p k i' := witt_variable_maps_to_component _ i'
    have hS : WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (teichm_ller_lift p k i') = WittVector.map Polynomial.C (teichm_ller_lift p k i') +
          (if i' = i then WittVector.teichmuller p Polynomial.X else 0) := witt_variable_maps_to_component _ i'
    have hd : WittVector.map ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
        (if i' = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
          else 0) =
        if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      split_ifs
      · rw [WittVector.map_teichmuller]; simp [Polynomial.coe_mapAlgHom]
      · exact map_zero _
    rw [map_add, map_add, witt_map_commutes_with_coeff_embedding, hS, hd, shift_map_rank_additivity.witt_vector_map_composition_weight_filtered_shift_deriv_3, h1, ← shift_map_rank_additivity.witt_vector_map_composition_weight_filtered_shift_deriv_3, hT, map_add,
      valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, shift_map_rank_additivity.witt_vector_map_composition_weight_filtered_shift_deriv_3, h2, add_assoc]
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    unfold valuation_weight_filtration.shift valuation_weight_filtration.trans
    rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, ev_commutes_with_alg_hom_graded_ideal_witt_constructions]
    exact congrArg (fun Z => ev k Z P) (funext existence_special_eigenvector)
  rw [← key, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  rfl
theorem trans_is_ring_hom (z : Fin n → WittVector p k) : principal_element_conditions pair_to_nat_index (trans z) := by
  rintro ⟨i, j⟩
  have hc : ∀ l, (ring_hom_agreement_on_vanishing_elements p k (MvPolynomial (V n) k) (z i)).coeff l ∈
      supported k {u : V n | pair_to_nat_index u < pair_to_nat_index (i, j)} := by
    intro l; rw [valuation_weight_filtration.ring_hom_agreement_on_vanishing_elements, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (teichm_ller_lift p k i).coeff l ∈ supported k {u : V n | pair_to_nat_index u < pair_to_nat_index (i, j)} := by
    intro l hl
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    apply X_mem_supported.2
    show pair_to_nat_index (i, l) < pair_to_nat_index (i, j)
    have := i.pos
    simp only [pair_to_nat_index]; nlinarith
  have key := coeff_add_carry_in_subring (supported k {u : V n | pair_to_nat_index u < pair_to_nat_index (i, j)}).toSubring j
    (fun l _ => hc l) hu
  have h := add_mem key (hc j)
  rw [sub_right_comm, sub_add_cancel] at h
  simpa [valuation_weight_filtration.trans, ev_coeff, teichm_ller_lift] using h
namespace shift_map_rank_additivity

theorem shift_X_formula (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (teichm_ller_lift p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  exact ev_coeff _ v
theorem witt_map_C_coeff (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (teichm_ller_lift p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [teichm_ller_lift, WittVector.map_coeff]
theorem teichmuller_coeff_supported_weight_filtered_shift_deriv_3 (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp
private theorem mem_supported_range_iff_coeff {s : Set (V n)} {f : (MvPolynomial (V n) k)[X]} :
    f ∈ (Polynomial.mapRingHom (supported k s).toSubring.subtype).range ↔
      ∀ a, f.coeff a ∈ supported k s := by
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (g.coeff a).2
  · intro h
    obtain ⟨g, hg⟩ := (Polynomial.lifts_iff_coeff_lifts (f := (supported k s).toSubring.subtype)
      f).2 fun a => ⟨⟨_, h a⟩, rfl⟩
    exact ⟨g, hg⟩
theorem support_function_set (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | pair_to_nat_index u ≤ pair_to_nat_index v} := by
  have hx : ∀ l ≤ v.2, (WittVector.map Polynomial.C (teichm_ller_lift p k v.1)).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | pair_to_nat_index u ≤ pair_to_nat_index v}).toSubring.subtype).range := by
    intro l hl
    rw [mem_supported_range_iff_coeff, witt_map_C_coeff]
    intro b
    rw [Polynomial.coeff_C]
    split_ifs
    · apply X_mem_supported.2
      show pair_to_nat_index (v.1, l) ≤ pair_to_nat_index v
      simp only [pair_to_nat_index]; gcongr
    · exact zero_mem _
  have hy : ∀ l, (if v.1 = i then
      WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | pair_to_nat_index u ≤ pair_to_nat_index v}).toSubring.subtype).range := by
    intro l; rw [mem_supported_range_iff_coeff]; intro b
    split_ifs
    · exact teichmuller_coeff_supported_weight_filtered_shift_deriv_3 _ l b
    · simp
  have h := add_mem (coeff_add_carry_in_subring _ v.2 (fun l hl => hx l hl.le) (fun l _ => hy l))
    (add_mem (hx v.2 le_rfl) (hy v.2))
  rw [sub_sub, sub_add_cancel] at h
  rw [shift_X_formula]
  exact mem_supported_range_iff_coeff.1 h a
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
    · subst h; rw [← C_1] at hc; rw [weighted_grading_homomorphism.constant_polynomial_support_is_zero hc]; simp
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

theorem graded_component_iff_coeff_weight {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (weight_filtered_subring σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl
theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (weight_value p) c + a = weight_value p v := by
  intro c hc
  have hW : coeff_in_filter_scaled (weight_filtered_subring (k := k) (V n) (weight_value p)) 1 v.2
      (WittVector.map Polynomial.C (teichm_ller_lift p k v.1) +
        if v.1 = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
        else 0) := by
    refine coeff_in_filter_scaled.add ?_ ?_
    · intro j _
      rw [witt_map_C_coeff, graded_component_iff_coeff_weight]
      intro b c' hc'
      rw [Polynomial.coeff_C] at hc'
      split_ifs at hc' with hb
      · rw [weighted_grading_homomorphism.variable_polynomial_support_is_single hc', weighted_grading_homomorphism.weight_single_eq, hb]; simp [weight_value]
      · simp at hc'
    · split_ifs
      · refine coeff_in_filter_scaled.teichmuller_valuation ?_
        rw [graded_component_iff_coeff_weight]; intro b c' hc'
        rw [Polynomial.coeff_X] at hc'
        split_ifs at hc' with hb
        · rw [← C_1] at hc'; rw [weighted_grading_homomorphism.constant_polynomial_support_is_zero hc', ← hb]; simp
        · simp at hc'
      · exact coeff_in_filter_scaled.integrable_zero_2
  have h := graded_component_iff_coeff_weight.1 (hW v.2 le_rfl) a c (by rw [shift_X_formula] at hc; exact hc)
  have h' : ((Finsupp.weight (weight_value p) c + a : ℕ) : ℤ) = ((weight_value p v : ℕ) : ℤ) := by
    rw [h]; simp [weight_value]
  exact_mod_cast h'
def shift_deriv (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shift_coeff_zero_eq_self, smul_eq_mul]
    ring

theorem eq_shift_coeff_one (i : Fin n) (P : MvPolynomial (V n) k) :
    shift_deriv (p := p) i P = (shift p k i P).coeff 1 := rfl
end shift_map_rank_additivity

theorem shift_is_frobenius_lift [CharP k p] [PerfectRing k p] :
    good_shift_structure (weight_value p) (pair_to_nat_index (n := n)) (fun i => shift p k i) := by
  refine ⟨fun v => pow_pos (Fact.out : Nat.Prime p).pos _, ?_,
    shift_map_rank_additivity.shift_coeff_zero_eq_self,
    shift_map_rank_additivity.hom, shift_map_rank_additivity.support_function_set, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [pair_to_nat_index] at h
    have ha := a.isLt
    have hc := c.isLt
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b = d := by
      rcases lt_trichotomy b d with homogeneous_poly_eval_bound_galois_valuation_analytic_structure | homogeneous_poly_eval_bound_galois_valuation_analytic_structure | homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      · exfalso; have : (b + 1) * n ≤ d * n := Nat.mul_le_mul_right _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure; nlinarith
      · exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure
      · exfalso; have : (d + 1) * n ≤ b * n := Nat.mul_le_mul_right _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure; nlinarith
    subst homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) rfl
  · intro F hF
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    refine all_pderivs_zero_not_irreducible (p := p) (fun v => ?_) hF
    refine derivation_zero_implies_pderiv_zero v.1 (shift_map_rank_additivity.shift_deriv (p := p) v.1) ?_ ?_ ?_
      (by rw [shift_map_rank_additivity.eq_shift_coeff_one]; exact cubic_diophantine_bound_for_helper_fn v.1) v.2
    · intro u hu
      simp [shift_map_rank_additivity.eq_shift_coeff_one, shift_map_rank_additivity.shift_X_formula, hu, shift_map_rank_additivity.witt_map_C_coeff]
    · simp [shift_map_rank_additivity.eq_shift_coeff_one, shift_map_rank_additivity.shift_X_formula, shift_map_rank_additivity.witt_map_C_coeff,
        WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    · intro j hj
      have := linear_coeff_sum_vanishes (p := p) (teichm_ller_lift p k v.1) j hj
      simpa [shift_map_rank_additivity.eq_shift_coeff_one, shift_map_rank_additivity.shift_X_formula, teichm_ller_lift] using this
end valuation_weight_filtration
