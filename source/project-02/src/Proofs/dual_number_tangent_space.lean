module
public import Proofs.group_law_structure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.addition_law_exists
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : functor_structure ρ)

def dual_number_alg_hom_of_derivation {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (δ : A → R)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = g a * δ b + g b * δ a)
    (hc : ∀ c : k, δ (algebraMap k A c) = 0) : A →ₐ[k] DualNumber R where
  toFun a := inl (g a) + inr (δ a)
  map_one' := by
    have := hc 1
    rw [map_one] at this
    ext <;> simp [this]
  map_mul' a b := by ext <;> simp [hmul] <;> ring
  map_zero' := by
    have h0 : δ 0 = 0 := by simpa using bound_add_diophantine_approximation_bounds_7 0 0
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [bound_add_diophantine_approximation_bounds_7]
  commutes' c := by ext <;> simp [hc, algebraMap_eq_inl']

theorem dual_number_alg_hom_apply_dual_number_tangent_space {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R)
    (δ : A → R) (bound_add_diophantine_approximation_bounds_7 hmul hc) (a : A) : dual_number_alg_hom_of_derivation g δ bound_add_diophantine_approximation_bounds_7 hmul hc a = inl (g a) + inr (δ a) := rfl

def derivation_to_dual_number_hom_dual_number_tangent_space {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) : L →ₐ[k] DualNumber L :=
  dual_number_alg_hom_of_derivation (AlgHom.id k L) D (fun a b => D.map_add a b)
    (fun a b => by simp [D.leibniz, smul_eq_mul]) (fun c => D.map_algebraMap c)

theorem derivation_dual_hom_apply {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) (t : L) :
    derivation_to_dual_number_hom_dual_number_tangent_space D t = inl t + inr (D t) := rfl

theorem taylor_coefficient_uniqueness_dual_number_tangent_space {R : Type} [CommRing R] [Algebra k R] {P : T.tree_truncation_data R} {j} {x y : Fin (r + 1) → R}
    (hx : T.solution_point_data P j x) (hy : T.solution_point_data P j y) : x = y := by
  have h := T.shift_le_eq_smul hx hy
  rwa [(T.valuation_condition_equiv_invariance hx).1, one_smul] at h

theorem taylor_coefficient_substitution {R : Type} [CommRing R] [Algebra k R] {P : T.tree_truncation_data R} {j} {x y : Fin (r + 1) → R}
    (hx : T.solution_point_data P j x) (h : x = y) : T.solution_point_data P j y := h ▸ hx

theorem taylor_coefficient_zero_polynomial_base_change {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.solution_point_data (0 : T.tree_truncation_data k) o e) (R : Type) [CommRing R]
    [Algebra k R] : T.solution_point_data (0 : T.tree_truncation_data R) o fun l => algebraMap k R (e l) := by
  have h := T.divisibility_condition_sigma_equiv (Algebra.ofId k R) h0
  rwa [map_zero] at h

theorem unique_solution_of_truncated_system {R : Type} [CommRing R] [Algebra k R] {P Q : T.tree_truncation_data R} {j} {x y : Fin (r + 1) → R}
    (hx : T.solution_point_data P j x) (hy : T.solution_point_data Q j y) (h : x = y) : P = Q := T.ext hx (h ▸ hy)

theorem taylor_map_composition {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (g : R →ₐ[k] U) (h : ∀ u, f' (f u) = g u) (P : T.tree_truncation_data R) :
    T.map f' (T.map f P) = T.map g P := by
  rw [T.map_map]; have : f'.comp f = g := AlgHom.ext h
  rw [this]

theorem has_root_lift_surjective_alg_hom {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (π : S →ₐ[k] R)
    (hπ : Function.Surjective π) (hnil : ∀ s, π s = 0 → IsNilpotent s) (P : T.tree_truncation_data S) {j}
    (h : ∃ y, T.solution_point_data (T.map π P) j y) : ∃ y, T.solution_point_data P j y := by
  obtain ⟨I, hI⟩ := T.isOpen P j
  have h1 : I.map π = ⊤ := (hI R π).1 h
  obtain ⟨a, ha, imaginary_part_inequality⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 (h1 ▸ Submodule.mem_top : (1 : R) ∈ I.map π)
  have hn : IsNilpotent (a - 1) := hnil _ (by simp [imaginary_part_inequality])
  have hu : IsUnit a := by simpa using hn.isUnit_one_add
  have hI' : I = ⊤ := Ideal.eq_top_of_isUnit_mem I ha hu
  obtain ⟨y, hy⟩ := (hI S (AlgHom.id k S)).2 (by simp [hI'])
  exact ⟨y, by rwa [T.map_id] at hy⟩

theorem triv_sq_zero_ext_nilpotent_of_fst_zero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] {s : TrivSqZeroExt R M} (h : s.fst = 0) : IsNilpotent s :=
  ⟨2, by ext <;> simp [pow_two, h]⟩

theorem aeval_commutes_alg_hom {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) : aeval (fun i => φ (x i)) p = φ (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

def iterated_ultrafilter_prod (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber (DualNumber R) :=
  dual_number_alg_hom_of_derivation ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => inl u.snd) (fun a b => by simp)
    (fun a b => by ext <;> simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dual_number_inclusion_explicit (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    iterated_ultrafilter_prod (k := k) R u = inl (inl u.fst) + inr (inl u.snd) := rfl

def swap (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber (DualNumber R) :=
  dual_number_alg_hom_of_derivation (dual_number_alg_hom_of_derivation ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
      (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl']))
    (fun s => inl s.fst.snd + inr s.snd.snd) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [dual_number_alg_hom_apply_dual_number_tangent_space] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

theorem dual_number_swap_explicit (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    swap (k := k) R s = inl (inl s.fst.fst + inr s.snd.fst) + inr (inl s.fst.snd + inr s.snd.snd) := rfl

def dual_number_negate_alg_hom (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber R :=
  dual_number_alg_hom_of_derivation (fstHom k R R) (fun u => -u.snd) (fun a b => by simp; ring) (fun a b => by simp; ring)
    (fun c => by simp [algebraMap_eq_inl'])

theorem dual_number_negate_explicit (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    dual_number_negate_alg_hom (k := k) R u = inl u.fst + inr (-u.snd) := rfl

theorem has_root_sub_dual_number {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.solution_point_data (0 : T.tree_truncation_data k) o e) (ht : T.dual_number_addition_condition o e)
    {R : Type} [CommRing R] [Algebra k R] {m m' : Fin (r + 1) → R} {P Q : T.tree_truncation_data (DualNumber R)}
    (hP : T.solution_point_data P o fun a => inl (algebraMap k R (e a)) + inr (m a))
    (hQ : T.solution_point_data Q o fun a => inl (algebraMap k R (e a)) + inr (m' a)) :
    T.solution_point_data (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (m a - m' a) := by
  have hN : T.solution_point_data (T.map (dual_number_negate_alg_hom R) Q) o fun a => inl (algebraMap k R (e a)) + inr (-m' a) :=
    taylor_coefficient_substitution T (T.divisibility_condition_sigma_equiv _ hQ) (by funext a; simp [dual_number_negate_explicit])
  have hz : Q + T.map (dual_number_negate_alg_hom R) Q = 0 :=
    unique_solution_of_truncated_system T (ht R m' (fun a => -m' a) Q _ hQ hN) (taylor_coefficient_zero_polynomial_base_change T h0 _) (by funext a; ext <;> simp [algebraMap_eq_inl'])
  have h := ht R m (fun a => -m' a) P _ hP hN
  rw [← neg_eq_of_add_eq_zero_right hz, ← sub_eq_add_neg] at h
  exact taylor_coefficient_substitution T h (by funext a; simp [sub_eq_add_neg])

theorem has_root_trivial_when_no_constraint {R : Type} [CommRing R] [Algebra k R] {P : T.tree_truncation_data R} {j} {x : Fin (r + 1) → R}
    (hP : T.solution_point_data P j x) (hj : ¬T.good_parametrization_structure j) (Q : T.tree_truncation_data R) (i) (y : Fin (r + 1) → R) : T.solution_point_data Q i y := by
  have : Subsingleton R := not_nontrivial_iff_subsingleton.mp fun h => hj (T.affine_open_contains_evaluation_range hP)
  obtain ⟨I, hI⟩ := T.isOpen Q i
  obtain ⟨z, hz⟩ := (hI R (AlgHom.id k R)).2 (Subsingleton.elim _ _)
  rw [T.map_id] at hz
  exact taylor_coefficient_substitution T hz (Subsingleton.elim _ _)

end valuation_height_bounds_3.derivation_height_main.addition_law_exists
