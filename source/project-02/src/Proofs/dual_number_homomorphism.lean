module
public import Proofs.polynomial_decomposition_index
public import Proofs.dual_number_tangent

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_dual_number {R : Type} [CommRing R] [Algebra k R] (ξ index_map_2 : Fin (r + 1) → R)
    (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun m => inl (ξ m) + inr (index_map_2 m) : Fin (r + 1) → DualNumber R) p =
      inl (aeval ξ p) + inr (∑ n, aeval ξ (pderiv n p) * index_map_2 n) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq => rw [map_add, hp, hq]; ext <;> simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, add_zero, zero_add,
        apply_ite (aeval ξ), map_zero, map_one, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul,
        zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
      rw [add_comm]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by ring)

namespace functor_with_localization_lift
variable {T : functor_structure ρ} {t : ℕ} {E : functor_with_localization_lift T t}

private def dual_number_unit {R : Type} [CommRing R] (w : R) : (DualNumber R)ˣ where
  val := inl 1 + inr w
  inv := inl 1 - inr w
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def dual_number_alg_hom (R : Type) [CommRing R] [Algebra k R] (w : R) : DualNumber k →ₐ[k] DualNumber R :=
  addition_law_exists.dual_number_alg_hom_of_derivation ((Algebra.ofId k R).comp (fstHom k k k)) (fun u => algebraMap k R u.snd * w)
    (fun a b => by simp [add_mul]) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

private theorem dual_number_alg_hom_apply_neighborhood_homogeneous_units (R : Type) [CommRing R] [Algebra k R] (w : R) (u : DualNumber k) :
    dual_number_alg_hom R w u = inl (algebraMap k R u.fst) + inr (algebraMap k R u.snd * w) := rfl

private theorem dual_number_alg_hom_unit_map (R : Type) [CommRing R] [Algebra k R] (w : R) :
    Units.map (dual_number_alg_hom (k := k) R w : DualNumber k →* DualNumber R) (dual_number_unit (1 : k)) = dual_number_unit w := by
  apply Units.ext
  ext <;> simp [dual_number_unit, dual_number_alg_hom_apply_neighborhood_homogeneous_units]

private theorem unit_div_dual_number_formula {R : Type} [CommRing R] [Algebra k R] (u : (DualNumber R)ˣ) :
    u / Units.map (((inlAlgHom k R R).comp (fstHom k R R) : DualNumber R →ₐ[k] DualNumber R) :
      DualNumber R →* DualNumber R) u =
      dual_number_unit ((u : DualNumber R).snd * ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  apply Units.ext
  have hu : ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst * (u : DualNumber R).fst = 1 := by
    rw [← fst_mul, Units.inv_mul, fst_one]
  rw [div_eq_mul_inv, Units.val_mul, Units.coe_map_inv]
  ext
  · simp [dual_number_unit]; linear_combination hu
  · simp [dual_number_unit, mul_comm]

private theorem dual_number_lift_trivial {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    eval_unit_option (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [eval_unit_option]

namespace auxiliary_structure_neighborhood_homogeneous_units
variable (D : E.auxiliary_structure_neighborhood_homogeneous_units) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (card_minus_one r t + 1)) k}

private theorem dual_number_lift_specialized {R : Type} [CommRing R] [Algebra k R] (b : Fin (r + 1))
    (x : {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}) (u : Fin t → Rˣ) :
    D.solution_point_data (D.sec b R x + E.normalized_weyl_element (.ofMul u)) ((index r t).symm (b, b, none)) (D.pad_with_one b x.1 u) := by
  refine ⟨Or.inl (by simp [is_diagonal_index]), ?_⟩
  have hidx : (index r t ((index r t).symm (b, b, none))).1 = b := by simp
  have key : ∀ (b' : Fin (r + 1)) (hb : b' = b) (h' : x.1 b' = 1 ∧ ∀ i, aeval x.1 (ρ i) = 0),
      D.sec b R x = D.sec b' R ⟨x.1, h'⟩ := by
    rintro _ rfl _; rfl
  have hat : T.solution_point_data (E.proj (D.sec b R x + E.normalized_weyl_element (.ofMul u))) (index r t ((index r t).symm (b, b, none))).1 x.1 := by
    rw [hidx, map_add, (E.exact _).2 ⟨_, rfl⟩, add_zero]
    exact D.shift_le_proj b R x
  refine ⟨x.1, u, hat, congrArg (· + _) (key _ hidx _), ?_⟩
  rw [hidx]

private theorem dual_number_lift_component_formula (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (m : Fin (card_minus_one r t + 1)) :
    D.pad_with_one b x 1 m = aeval x (X (index r t m).2.1 * D.H b (index r t m).1 (index r t m).2.2) := by
  simp [pad_with_one, dual_number_lift_trivial]

private theorem dual_number_lift_single_unit_extension (hT : ∀ j, T.good_parametrization_structure j) (hV : D.vanishing_at_points ρ') (hC : D.is_data_bundle ρ')
    {o : Fin (card_minus_one r t + 1)} {e : Fin (card_minus_one r t + 1) → k}
    (h0 : (D.group hT hV hC).solution_point_data (0 : E.tree_truncation_data k) o e) (j : Fin t) :
    ∃ κ : Fin (card_minus_one r t + 1) → k, (D.group hT hV hC).solution_point_data
      (E.normalized_weyl_element (.ofMul (Pi.mulSingle j (dual_number_unit (1 : k))))) o fun a => inl (e a) + inr (κ a) := by
  set G := D.group hT hV hC
  have h1 : (fun i => Units.map (fstHom k k k : DualNumber k →* k) ((Pi.mulSingle j (dual_number_unit (1 : k)) : Fin t → (DualNumber k)ˣ) i)) = 1 := by
    funext i
    by_cases hij : i = j
    · subst hij; apply Units.ext; simp [dual_number_unit]
    · simp [Pi.mulSingle_apply, hij]
  have hz : E.map (fstHom k k k) (E.normalized_weyl_element (.ofMul (Pi.mulSingle j (dual_number_unit (1 : k))))) = 0 := by
    rw [E.functor_lift, h1, ofMul_one, map_zero]
  have k_nonneg : G.solution_point_data (G.map (fstHom k k k) (E.normalized_weyl_element (.ofMul (Pi.mulSingle j (dual_number_unit (1 : k)))))) o e := by
    change G.solution_point_data (E.map (fstHom k k k) _) o e
    rw [hz]; exact h0
  obtain ⟨y, hy⟩ := addition_law_exists.has_root_lift_surjective_alg_hom G (fstHom k k k) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => addition_law_exists.triv_sq_zero_ext_nilpotent_of_fst_zero hs) _ ⟨e, k_nonneg⟩
  have hfst := addition_law_exists.taylor_coefficient_uniqueness_dual_number_tangent_space G (G.divisibility_condition_sigma_equiv (fstHom k k k) hy) k_nonneg
  refine ⟨fun a => (y a).snd, addition_law_exists.taylor_coefficient_substitution G hy (funext fun a => ?_)⟩
  have := congrFun hfst a
  ext <;> simp_all

private theorem dual_number_lift_multiple_unit_extension (hT : ∀ j, T.good_parametrization_structure j) (hV : D.vanishing_at_points ρ') (hC : D.is_data_bundle ρ')
    {o : Fin (card_minus_one r t + 1)} {e : Fin (card_minus_one r t + 1) → k}
    (h0 : (D.group hT hV hC).solution_point_data (0 : E.tree_truncation_data k) o e) {κ : Fin t → Fin (card_minus_one r t + 1) → k}
    (hκ : ∀ j, (D.group hT hV hC).solution_point_data (E.normalized_weyl_element (.ofMul (Pi.mulSingle j (dual_number_unit (1 : k))))) o
      fun a => inl (e a) + inr (κ j a))
    {R : Type} [CommRing R] [Algebra k R] (w : Fin t → R) :
    (D.group hT hV hC).solution_point_data (E.normalized_weyl_element (.ofMul fun i => dual_number_unit (w i))) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j, algebraMap k R (κ j a) * w j) := by
  set G := D.group hT hV hC
  have ht := addition_law_exists.tangent_space_basis_from_zero G h0
  have key : ∀ s : Finset (Fin t), G.solution_point_data (E.normalized_weyl_element (.ofMul fun i => if i ∈ s then dual_number_unit (w i) else 1)) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j ∈ s, algebraMap k R (κ j a) * w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false, Finset.sum_empty]
      rw [show (Additive.ofMul fun _ : Fin t => (1 : (DualNumber R)ˣ)) = 0 from ofMul_one, map_zero]
      exact addition_law_exists.taylor_coefficient_substitution G (addition_law_exists.taylor_coefficient_zero_polynomial_base_change G h0 _) (funext fun a => by ext <;> simp [algebraMap_eq_inl'])
    | insert j s hj ih =>
      have hsplit : (fun i => if i ∈ insert j s then dual_number_unit (w i) else 1) =
          (fun i => if i ∈ s then dual_number_unit (w i) else 1) *
            fun i => Units.map (dual_number_alg_hom (k := k) R (w j) : DualNumber k →* DualNumber R) ((Pi.mulSingle j (dual_number_unit (1 : k)) : Fin t → (DualNumber k)ˣ) i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj, dual_number_alg_hom_unit_map]
        · simp [hij, Pi.mulSingle_apply]
      rw [hsplit, ofMul_mul, map_add, ← E.functor_lift]
      have h2 := addition_law_exists.taylor_coefficient_substitution G (G.divisibility_condition_sigma_equiv (dual_number_alg_hom (k := k) R (w j)) (hκ j))
        (funext fun a => by simp [dual_number_alg_hom_apply_neighborhood_homogeneous_units] :
          (fun a => dual_number_alg_hom  (k := k) R (w j) (inl (e a) + inr (κ j a))) =
            fun a => inl (algebraMap k R (e a)) + inr (algebraMap k R (κ j a) * w j))
      exact addition_law_exists.taylor_coefficient_substitution G (ht R _ _ _ _ ih h2) (funext fun a => by rw [Finset.sum_insert hj, add_comm (algebraMap k R (κ j a) * w j)])
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

theorem dual_number_lift_main_decomposition (hT : ∀ j, T.good_parametrization_structure j) (hV : D.vanishing_at_points ρ') (hC : D.is_data_bundle ρ') {o : Fin (card_minus_one r t + 1)}
    {e : Fin (card_minus_one r t + 1) → k} (h0 : (D.group hT hV hC).solution_point_data (0 : E.tree_truncation_data k) o e)
    {c : Fin (card_minus_one r t + 1) → Fin (card_minus_one r t + 1) → Fin (card_minus_one r t + 1) →
      MvPolynomial (Fin (card_minus_one r t + 1)) k}
    (row_op_closed : (D.group hT hV hC).dual_number_subtraction_condition o e c) (a : Fin (card_minus_one r t + 1)) (l : Fin (r + 1)) :
    ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      ∀ (R : Type) [CommRing R] [Algebra k R] (ξ index_map_2 : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
        ξ l = 1 → index_map_2 l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (index_map_2 m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
        ∑ m, aeval (fun m => (D.pad_with_one l (fun m => inl (ξ m) + inr (index_map_2 m)) U m).fst)
            (c a ((index r t).symm (l, l, none)) m) * (D.pad_with_one l (fun m => inl (ξ m) + inr (index_map_2 m)) U m).snd =
          ∑ m, aeval ξ (P m) * index_map_2 m +
            ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  choose κ hκ using fun j => dual_number_lift_single_unit_extension D hT hV hC h0 j
  set G := D.group hT hV hC
  set c0 := (index r t).symm (l, l, none)
  set Y : Fin (card_minus_one r t + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun m => X (index r t m).2.1 * D.H l (index r t m).1 (index r t m).2.2 with hY
  refine ⟨fun n => ∑ m, bind₁ Y (c a c0 m) * pderiv n (Y m), fun j => κ j a, ?_⟩
  intro R _ _ ξ index_map_2 U hl hl' hρ
  set x_divides_polynomial_minus_constant_term : Fin (r + 1) → DualNumber R := fun m => inl (ξ m) + inr (index_map_2 m) with h_def_7
  have hxd : x_divides_polynomial_minus_constant_term l = 1 ∧ ∀ i, aeval x_divides_polynomial_minus_constant_term (ρ i) = 0 := ⟨by simp [x_divides_polynomial_minus_constant_term, hl, hl'], hρ⟩
  let π : DualNumber R →ₐ[k] DualNumber R := (inlAlgHom k R R).comp (fstHom k R R)
  have hπ : ∀ v, π v = inl v.fst := fun v => rfl
  have alg_hom_result : ∀ u : Fin t → (DualNumber R)ˣ, G.solution_point_data (D.sec l _ ⟨x_divides_polynomial_minus_constant_term, hxd⟩ + E.normalized_weyl_element (.ofMul u) -
      E.map π (D.sec l _ ⟨x_divides_polynomial_minus_constant_term, hxd⟩ + E.normalized_weyl_element (.ofMul u))) o fun a => inl (algebraMap k R (e a)) +
        inr (∑ m, aeval (fun m => (D.pad_with_one l x_divides_polynomial_minus_constant_term u m).fst) (c a c0 m) * (D.pad_with_one l x_divides_polynomial_minus_constant_term u m).snd) := by
    intro u
    have hP := dual_number_lift_specialized D l ⟨x_divides_polynomial_minus_constant_term, hxd⟩ u
    refine row_op_closed R c0 _ _ _ _ (addition_law_exists.taylor_coefficient_substitution G hP (funext fun m => (inl_fst_add_inr_snd_eq _).symm)) ?_
    exact addition_law_exists.taylor_coefficient_substitution G (G.divisibility_condition_sigma_equiv π hP) (funext fun m => hπ _)
  have h1 := alg_hom_result U
  have hS := alg_hom_result 1
  rw [ofMul_one, map_zero, add_zero] at hS
  have hB : G.solution_point_data (E.normalized_weyl_element (.ofMul U) - E.map π (E.normalized_weyl_element (.ofMul U))) o fun a => inl (algebraMap k R (e a)) +
      inr (∑ j, algebraMap k R (κ j a) *
        ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
    have hU : E.normalized_weyl_element (.ofMul U) - E.map π (E.normalized_weyl_element (.ofMul U)) = E.normalized_weyl_element (.ofMul fun i =>
        dual_number_unit ((U i : DualNumber R).snd * (((U i)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
      rw [E.functor_lift, ← map_sub, ← ofMul_div]
      congr 1
      congr 1
      funext i
      rw [Pi.div_apply]
      exact unit_div_dual_number_formula (U i)
    rw [hU]
    exact dual_number_lift_multiple_unit_extension D hT hV hC h0 hκ _
  have hsum := addition_law_exists.tangent_space_basis_from_zero G h0 R _ _ _ _ hS hB
  have heq : D.sec l _ ⟨x_divides_polynomial_minus_constant_term, hxd⟩ + E.normalized_weyl_element (.ofMul U) - E.map π (D.sec l _ ⟨x_divides_polynomial_minus_constant_term, hxd⟩ + E.normalized_weyl_element (.ofMul U)) =
      (D.sec l _ ⟨x_divides_polynomial_minus_constant_term, hxd⟩ - E.map π (D.sec l _ ⟨x_divides_polynomial_minus_constant_term, hxd⟩)) +
        (E.normalized_weyl_element (.ofMul U) - E.map π (E.normalized_weyl_element (.ofMul U))) := by
    rw [map_add]; abel
  have h2 := congrArg TrivSqZeroExt.snd
    (congrFun (addition_law_exists.taylor_coefficient_uniqueness_dual_number_tangent_space G h1 ((congrArg (fun P => G.solution_point_data P o _) heq).mpr hsum)) a)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h2
  rw [h2]
  congr 1
  have hc : ∀ m, D.pad_with_one l x_divides_polynomial_minus_constant_term 1 m = inl (aeval ξ (Y m)) + inr (∑ n, aeval ξ (pderiv n (Y m)) * index_map_2 n) :=
    fun m => by rw [dual_number_lift_component_formula, aeval_dual_number]
  have hb : ∀ p, aeval (fun m => aeval ξ (Y m)) p = aeval ξ (bind₁ Y p) := fun p => (aeval_bind₁ _ _ _).symm
  simp only [hc, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, hb]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end auxiliary_structure_neighborhood_homogeneous_units
end functor_with_localization_lift
end valuation_height_bounds_3.derivation_height_main
