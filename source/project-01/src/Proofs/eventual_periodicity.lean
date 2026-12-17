import Proofs.valuation_transfer_blowup
set_option autoImplicit false

namespace transcendence_bounded_freeness.reduction_norm_bound
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 reduction_valuation_roth.compatible_tau_lie
noncomputable section

section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {g : V → V} {δ : ℕ} {y : V}
def matroid_structure_entropy_decomposition_determinant_2 (K : Type) [Field K] [Module K V] (g : V → V) (y : V) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ g^[n] y = c • g^[m] y
variable (hg : ∀ (c : K) y, g (c • y) = c ^ δ • g y)
include hg
theorem iterate_ev_scaling (n : ℕ) (c : K) (y : V) : g^[n] (c • y) = c ^ δ ^ n • g^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg, ← pow_mul, pow_succ]
theorem matroid_structure_entropy_decomposition_determinant_2.smul (h : matroid_structure_entropy_decomposition_determinant_2 K g y) {c : K} (hc : c ≠ 0) : matroid_structure_entropy_decomposition_determinant_2 K g (c • y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, c ^ δ ^ n * e * (c ^ δ ^ m)⁻¹, h1, by
    rw [iterate_ev_scaling hg, iterate_ev_scaling hg, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ hc)]⟩
theorem matroid_structure_entropy_decomposition_determinant_2.primrec_fst_of_tuple (h : matroid_structure_entropy_decomposition_determinant_2 K g y) : matroid_structure_entropy_decomposition_determinant_2 K g (g y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, e ^ δ, h1, by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', Function.iterate_succ_apply',
      h2, hg]⟩
theorem matroid_structure_entropy_decomposition_determinant_2.lift (h : matroid_structure_entropy_decomposition_determinant_2 K g y) (hδ : δ ≠ 0) {g' : V' → V'} {r : ℕ} {Z : V → V' → Prop} (step : ∀ v z, Z v z → Z (g v) (g' z))
    (scale : ∀ v z (c : K), c ≠ 0 → Z v z → Z (c • v) (c ^ r • z)) (fin : ∀ v, {z | Z v z}.Finite) {w : V'} (hw : Z y w) :
    matroid_structure_entropy_decomposition_determinant_2 K g' w := by
  obtain ⟨m, p, c, hc, he⟩ : ∃ (m p : ℕ) (c : K), c ≠ 0 ∧ g^[p + 1] (g^[m] y) = c • g^[m] y := by
    obtain ⟨m, n, c, h1, h2⟩ := h
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨n, 0, 1, one_ne_zero, by rw [h2, iterate_ev_scaling hg]; simp [hδ]⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
      exact ⟨m, p, c, hc, by rw [← h2, ← Function.iterate_add_apply, add_comm, add_assoc]⟩
  have key : ∀ s, ∃ e : K, e ≠ 0 ∧ g^[(p + 1) * s + m] y = e • g^[m] y := fun s => by
    induction s with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ s ih =>
      obtain ⟨e, h1, h2⟩ := ih
      exact ⟨e ^ δ ^ (p + 1) * c, mul_ne_zero (pow_ne_zero _ h1) hc, by
        rw [show (p + 1) * (s + 1) + m = (p + 1) + ((p + 1) * s + m) by ring, Function.iterate_add_apply, h2, iterate_ev_scaling hg, he,
          smul_smul]⟩
  choose e e0 e1 using key
  have it : ∀ t, Z (g^[t] y) (g'^[t] w) := fun t => by
    induction t with
    | zero => exact hw
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun s : ℕ => (e s)⁻¹ ^ r • g'^[(p + 1) * s + m] w)
    (fun s => by
      have := scale _ _ _ (inv_ne_zero (e0 s)) (it ((p + 1) * s + m))
      rwa [e1, inv_smul_smul₀ (e0 s)] at this) (fin (g^[m] y))
  refine ⟨_, _, e b ^ r * (e a)⁻¹ ^ r, Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 p.succ_pos) m, ?_⟩
  rw [← smul_smul, show _ • _ = _ • _ from h2, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (e0 b))]
end

theorem lin_map_smul {M δ : ℕ} {k : Type} [Field k] {F : Fin (M + 1) → tangent_space_structure M k} (hF : ∀ j, (F j).IsHomogeneous δ) (c : k)
    (y : Fin (M + 1) → k) : primrec_fst_of_tuple F (c • y) = c ^ δ • primrec_fst_of_tuple F y := funext fun j => aeval_homogeneous_scaling_valuation_filtration (hF j) c y

variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {ι ι' : Type}

theorem germ_forall_swap {T : Type} {φ : σ.I → T → Prop} (h : ∀ u : σ.I → T, ∀ᶠ i in σ.U, φ i (u i)) : ∀ᶠ i in σ.U, ∀ a, φ i a :=
  by_contra fun hn => by
  obtain ⟨u, hu⟩ := ((Ultrafilter.eventually_not.2 hn).mono fun i h => not_forall.1 h).choice
  obtain ⟨i, a, b⟩ := (hu.and (h u)).exists
  exact a b
def succ_from_bound (y : ι → σ.Q) (i : σ.I) : ι → dual_algebraic_closure_Q := fun j => σ.rep (y j) i
def block_map (u : σ.I → ι → dual_algebraic_closure_Q) : ι → σ.Q := fun j => ((fun i => u i j : σ.I → dual_algebraic_closure_Q) : σ.Q)
theorem representative_assemble_roundtrip [Finite ι] (u : σ.I → ι → dual_algebraic_closure_Q) : ∀ᶠ i in σ.U, succ_from_bound (block_map u) i = u i :=
  (eventually_all.2 fun j => σ.rep_of_coe_eventually_eq fun i => u i j).mono fun _ h => funext h
theorem bounded_scalar_mul [Finite ι] (c : σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, succ_from_bound (c • y) i = σ.rep c i • succ_from_bound y i :=
  (eventually_all.2 fun j => σ.ultraproduct_rep_mul c (y j)).mono fun _ h => funext h
def torus_section (P : MvPolynomial ι σ.Q) : MvPolynomial ι (σ.I → dual_algebraic_closure_Q) := ∑ α ∈ P.support, monomial α (σ.rep (P.coeff α))
def probability_x (P : MvPolynomial ι σ.Q) (i : σ.I) : MvPolynomial ι dual_algebraic_closure_Q := MvPolynomial.map (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i) (torus_section P)
open Classical in
theorem coeff_evaluate_at_index (P : MvPolynomial ι σ.Q) (i : σ.I) (α : ι →₀ ℕ) :
    (probability_x P i).coeff α = if P.coeff α = 0 then 0 else σ.rep (P.coeff α) i := by
  rw [probability_x, coeff_map, torus_section]
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs <;> rfl
theorem rep_coeff_eq_eval_coeff (P : MvPolynomial ι σ.Q) (α : ι →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (P.coeff α) i = (probability_x P i).coeff α :=
  (σ.rep_eq_zero_iff (P.coeff α)).mono fun i h => by
    rw [coeff_evaluate_at_index]
    split_ifs with e
    exacts [h.2 e, rfl]
theorem homogeneous_preserved_by_eval {P : MvPolynomial ι σ.Q} {δ : ℕ} (h : P.IsHomogeneous δ) (i : σ.I) : (probability_x P i).IsHomogeneous δ := fun α hα =>
  h fun e => hα (by rw [coeff_evaluate_at_index, if_pos e])
theorem aeval_commutes_with_eval_valuation_transfer_blowup_scaling (P : MvPolynomial ι σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (succ_from_bound y i) (probability_x P i) := by
  have e : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) (torus_section P) = P := by
    rw [torus_section, map_sum]
    exact (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (σ.rep_coe_eq_ultraproduct_valuation_measure _))).trans P.as_sum.symm
  have e' := map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) (fun j => σ.rep (y j)) (torus_section P)
  rw [e, show (Germ.coeRingHom (σ.U : Filter σ.I) ∘ fun j => σ.rep (y j)) = y from funext fun j => σ.rep_coe_eq_ultraproduct_valuation_measure _] at e'
  exact (σ.rep_coe_eventually_eq e'.symm).mono fun i h => h.trans (map_eval (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i) _ _)
theorem ideal_membership_via_germs [Finite ι] [Finite ι'] (Γ : Ideal (MvPolynomial (ι ⊕ ι') σ.Q)) : ∃ Z : σ.I → (ι → dual_algebraic_closure_Q) → (ι' → dual_algebraic_closure_Q) → Prop,
    ∀ v z, Γ ≤ witt_ideal σ.Q (Sum.elim v z) ↔ ∀ᶠ i in σ.U, Z i (succ_from_bound v i) (succ_from_bound z i) := by
  obtain ⟨s, rfl⟩ : Γ.FG := IsNoetherian.noetherian Γ
  refine ⟨fun i v z => ∀ g ∈ s, aeval (Sum.elim v z) (probability_x g i) = 0, fun v z => ?_⟩
  rw [Ideal.span_le, eventually_all_finset]
  refine forall₂_congr fun g _ => (σ.ultraproduct_eq_iff_ae (a := aeval (Sum.elim v z) g) (b := 0)).trans (eventually_congr ?_)
  filter_upwards [aeval_commutes_with_eval_valuation_transfer_blowup_scaling g (Sum.elim v z), σ.rep_zero_eventually] with i a b
  rw [a, b, show succ_from_bound (Sum.elim v z) i = Sum.elim (succ_from_bound v i) (succ_from_bound z i) from funext fun j => by cases j <;> rfl]

theorem map_field_element (D : exterior_clifford_module_structure σ) (j : Fin (D.M + 1)) : (D.F j).IsHomogeneous D.δ := fun α hα => by_contra fun e => hα (σ.ultraproduct_eq_iff_ae.2 (by
  filter_upwards [D.lim j α, σ.rep_zero_eventually] with i a b
  rw [a, b]; exact by_contra fun h => e (D.is_homogeneous_7 i j h)))
theorem linear_combination_commutes_with_eval (D : exterior_clifford_module_structure σ) (y : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, succ_from_bound (primrec_fst_of_tuple D.F y) i = primrec_fst_of_tuple (D.f i) (succ_from_bound y i) := by
  filter_upwards [eventually_all.2 fun j => aeval_commutes_with_eval_valuation_transfer_blowup_scaling (D.F j) y, eventually_all.2 fun j => (eventually_all_finite
    (Finsupp.finite_of_nat_weight_le (1 : Fin (D.M + 1) → ℕ) (fun _ => one_ne_zero) D.δ)).2 fun α _ =>
      (D.lim j α).and (rep_coeff_eq_eval_coeff (D.F j) α)] with i a b
  refine funext fun j => (a j).trans (congrArg _ (MvPolynomial.ext _ _ fun α => by_contra fun e => ?_))
  refine e ((b j α (le_of_eq (by_contra fun h => e ?_))).elim fun c d => d.symm.trans c)
  have c : (D.f i j).coeff α = 0 := by_contra fun c => h (D.is_homogeneous_7 i j c)
  rw [c]; exact by_contra fun c => h (homogeneous_preserved_by_eval (map_field_element D j) i c)

def iterated_power_tower_bounded_height_finiteness (t : σ.I → dual_algebraic_closure_Q ≃ₐ[ℚ] dual_algebraic_closure_Q) : σ.Q →+* σ.Q where
  toFun a := ((fun i => t i (σ.rep a i) : σ.I → dual_algebraic_closure_Q) : σ.Q)
  map_one' := Germ.coe_eq.2 (σ.rep_one_eventually.mono fun i h => (congrArg (t i) h).trans (map_one _))
  map_zero' := Germ.coe_eq.2 (σ.rep_zero_eventually.mono fun i h => (congrArg (t i) h).trans (map_zero _))
  map_mul' a b := Germ.coe_eq.2 ((σ.ultraproduct_rep_mul a b).mono fun i h => (congrArg (t i) h).trans (map_mul _ _ _))
  map_add' a b := Germ.coe_eq.2 ((σ.rep_add a b).mono fun i h => (congrArg (t i) h).trans (map_add _ _ _))
theorem rational_iff_galois_invariant {a : σ.Q} : poly_roots_set a ↔ ∀ τ ∈ Set.range (iterated_power_tower_bounded_height_finiteness (σ := σ)), τ a = a := by
  refine ⟨?_, fun h => ?_⟩
  · rintro h _ ⟨t, rfl⟩
    exact Eq.trans (Germ.coe_eq.2 (h.mono fun i ⟨q, e⟩ => by show t i _ = _; rw [e, map_ratCast])) (σ.rep_coe_eq_ultraproduct_valuation_measure a)
  · refine (germ_forall_swap (φ := fun i (t : dual_algebraic_closure_Q ≃ₐ[ℚ] dual_algebraic_closure_Q) => t (σ.rep a i) = σ.rep a i) fun t =>
      Germ.coe_eq.1 ((h _ ⟨t, rfl⟩).trans (σ.rep_coe_eq_ultraproduct_valuation_measure a).symm)).mono fun i h => ?_
    obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 h
    exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩

theorem module_set_closed_smul (D : exterior_clifford_module_structure σ) {y : Fin (D.M + 1) → σ.Q} (h0 : y ≠ 0) (h1 : D.I ≤ witt_ideal σ.Q y)
    (h2 : ∀ᶠ i in σ.U, matroid_structure_entropy_decomposition_determinant_2 dual_algebraic_closure_Q (primrec_fst_of_tuple (D.f i)) (succ_from_bound y i)) {c : σ.Q} (hc : c ≠ 0) (h3 : ∀ j, poly_roots_set (c * y j)) : c • y ∈ D.P := by
  refine ⟨smul_ne_zero hc h0, homogeneous_ideal_kernel_containment D.hom (fun _ _ h _ => h1 h) c, h3, ?_⟩
  filter_upwards [h2, bounded_scalar_mul c y, σ.rep_eq_zero_iff c] with i a b d
  show matroid_structure_entropy_decomposition_determinant_2 dual_algebraic_closure_Q (primrec_fst_of_tuple (D.f i)) (succ_from_bound (c • y) i)
  rw [b]; exact a.smul (lin_map_smul (D.is_homogeneous_7 i)) fun e => hc (d.1 e)

theorem hermitian_norm : every_data_has_dense_range := fun σ D => by
  obtain ⟨L, _, _, x, hx, -⟩ := surj_units_and_elements D.I D.prime
  have e := kernel_up_eq_kernel.trans hx
  have hδ : D.δ ≠ 0 := (zero_lt_two.trans_le D.two).ne'
  have hd : ∀ G ∉ D.I, ∃ p ∈ D.P, aeval p G ≠ 0 := fun G hG => by_contra fun hn => hG (by
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun m _ => by_contra fun a => ?_
    obtain ⟨p, hp, b⟩ := D.dense _ m (homogeneousComponent_isHomogeneous m G) a
    have := toPoly_scaling_proportionality (x := p) (G := G) (H := 0) (β := 0) (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : σ.Q)) (Nat.cast_injective.comp Nat.succ_injective)) (by
        rintro _ ⟨n, rfl⟩
        rw [zero_mul]
        exact by_contra fun c => hn ⟨_, module_set_closed_smul D.toexterior_clifford_module_structure hp.1 hp.2.1 hp.2.2.2 (Nat.cast_ne_zero.2 n.succ_ne_zero) fun j =>
          rational_iff_galois_invariant.2 fun τ hτ => by rw [map_mul, map_natCast, rational_iff_galois_invariant.1 (hp.2.2.1 j) τ hτ], c⟩)
    exact b ((coeff_eq_aeval_homogeneous_component G m).symm.trans (by rw [this]; simp)))
  obtain ⟨l, hl⟩ : ∃ l, up σ.Q x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hd 1 ((Ideal.ne_top_iff_one _).1 D.prime.ne_top)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hp.2.1 (e.le ((aeval_X _ l).trans h))))⟩
  obtain ⟨C⟩ := val_compatibility (Set.range (iterated_power_tower_bounded_height_finiteness (σ := σ))) (Y := D.P) hδ top_up_generates (by rw [e]; exact D.hom) hl (map_field_element D.toexterior_clifford_module_structure)
    (by rw [e]; exact D.maps) (by rw [e]; exact D.nd) (by rw [e]; exact D.dim) (by rw [e]; exact fun p hp => hp.2.1)
    (by rw [e]; exact hd) fun p hp τ hτ => ⟨fun i => rational_iff_galois_invariant.1 (hp.2.2.1 i) τ hτ, by
      obtain ⟨c, hc⟩ := D.stab_u p hp
      exact ⟨c, fun h => hc.1 (by rw [h, zero_smul]), fun i => rational_iff_galois_invariant.1 (hc.2.2.1 i) τ hτ⟩⟩
  let E : exterior_clifford_module_structure σ := ⟨C.N, D.δ, D.two, fun i j => probability_x (C.G j) i, fun i j => homogeneous_preserved_by_eval (C.is_homogeneous_9 j) i, C.G, fun j α => rep_coeff_eq_eval_coeff _ α, C.I,
    C.prime, C.hom, C.maps, C.nd⟩
  obtain ⟨Z, morphism_evaluation_at_points⟩ := ideal_membership_via_germs C.Γ
  have hZ' : ∀ v z, (∀ᶠ i in σ.U, Z i (v i) (z i)) → C.Γ ≤ witt_ideal σ.Q (Sum.elim (block_map v) (block_map z)) := fun v z h => (morphism_evaluation_at_points _ _).2 (by
    filter_upwards [h, representative_assemble_roundtrip v, representative_assemble_roundtrip z] with i a b c
    rwa [b, c])
  have term_one_x := germ_forall_swap (φ := fun i (u : _ × _) => Z i u.1 u.2 → Z i (primrec_fst_of_tuple (D.f i) u.1) (primrec_fst_of_tuple (E.f i) u.2)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      filter_upwards [(morphism_evaluation_at_points _ _).1 (C.step _ _ (hZ' _ _ h)), linear_combination_commutes_with_eval D.toexterior_clifford_module_structure (block_map fun i => (u i).1), linear_combination_commutes_with_eval E (block_map fun i => (u i).2),
        representative_assemble_roundtrip fun i => (u i).1, representative_assemble_roundtrip fun i => (u i).2] with i a b c d d'
      rw [← d, ← d', ← b, ← c]; exact a
  have total_scale := germ_forall_swap (φ := fun i (u : _ × _ × dual_algebraic_closure_Q) => u.2.2 ≠ 0 ∧ Z i u.1 u.2.1 → Z i (u.2.2 • u.1) (u.2.2 ^ C.r • u.2.1)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨c, hc⟩ : ∃ c : σ.Q, ∀ᶠ i in σ.U, σ.rep c i = (u i).2.2 := ⟨_, σ.rep_of_coe_eventually_eq fun i => (u i).2.2⟩
      obtain ⟨i, a, b, d⟩ := (h.and (hc.and (σ.rep_eq_zero_iff c))).exists
      filter_upwards [(morphism_evaluation_at_points _ _).1 (C.scale _ _ c (fun e => a.1 (b.symm.trans (d.2 e))) (hZ' _ _ (h.mono fun _ h => h.2))),
        bounded_scalar_mul c (block_map fun i => (u i).1), bounded_scalar_mul (c ^ C.r) (block_map fun i => (u i).2.1), representative_assemble_roundtrip fun i => (u i).1,
        representative_assemble_roundtrip fun i => (u i).2.1, hc, σ.rep_pow c C.r] with i a b c d d' f g
      rwa [b, c, d, d', g, f] at a
  have power_p_minus_one_in_closure := germ_forall_swap (φ := fun i (u : _ × (ℕ → _)) => (∀ n, Z i u.1 (u.2 n)) → ¬ Function.Injective u.2) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => block_map fun i => (u i).2 n)
        (fun n => hZ' _ _ (h.mono fun _ h => h n)) (C.fin (block_map fun i => (u i).1))
      filter_upwards [representative_assemble_roundtrip fun i => (u i).2 a, representative_assemble_roundtrip fun i => (u i).2 b] with i c d f
      exact h1.ne (f (c.symm.trans ((congrArg (succ_from_bound · i) h2).trans d)))
  refine ⟨⟨E, D.κ, D.pos, C.dim, fun y hy => ?_, fun G _ _ hG => ?_⟩, C.lin, C.transfer_ideal_transfer⟩
  · have a0 : primrec_fst_of_tuple C.G y ≠ 0 := fun h => hy.1 (C.nd y hy.2.1 h)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 a0
    replace hl : aeval y (C.G l) ≠ 0 := hl
    refine ⟨_, module_set_closed_smul E a0 (fun P hP => (aeval_bind₁ y C.G P).symm.trans (hy.2.1 (C.maps P hP))) ?_ (inv_ne_zero hl) fun j =>
      rational_iff_galois_invariant.2 fun τ hτ => ?_⟩
    · filter_upwards [hy.2.2.2, linear_combination_commutes_with_eval E y] with i a b
      exact b ▸ matroid_structure_entropy_decomposition_determinant_2.primrec_fst_of_tuple (lin_map_smul (E.is_homogeneous_7 i)) a
    · have := mem_kernel_iff_aeval_zero.1 (hy.2.1 (C.twist τ hτ j l))
      have s := ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ τ (fun _ => rfl) fun i => rational_iff_galois_invariant.1 (hy.2.2.1 i) τ hτ
      rw [map_sub, map_mul, map_mul, ← s, ← s, sub_eq_zero] at this
      rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero τ).2 hl) hl]
      exact this.trans (mul_comm _ _)
  · obtain ⟨p, hp, z, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := C.dense (G * X 0) fun h => (C.prime.mem_or_mem h).elim hG fun h =>
      X_ne_zero _ (C.lin _ h (isHomogeneous_X _ _))
    rw [map_mul, aeval_X, mul_ne_zero_iff] at a_le_t_minus_invR_times_J_with_Q
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, a_le_t_minus_invR_times_J_with_Q.2⟩, a2, fun j => rational_iff_galois_invariant.2 fun τ hτ => a3 τ hτ j, ?_⟩, a_le_t_minus_invR_times_J_with_Q.1⟩
    filter_upwards [hp.2.2.2, (morphism_evaluation_at_points _ _).1 a1, term_one_x, total_scale, power_p_minus_one_in_closure] with i box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold
    exact matroid_structure_entropy_decomposition_determinant_2.lift (lin_map_smul (D.is_homogeneous_7 i)) box_power hδ (fun v z => card_le_two_pow_threshold (v, z)) (fun v z c hc h => complex_expression_le_bound (v, z, c) ⟨hc, h⟩)
      (fun v => by_contra fun h => bound_le_two_pow_threshold (v, fun n => (Set.Infinite.natEmbedding _ h n).1)
        (fun n => (Set.Infinite.natEmbedding _ h n).2) (Subtype.val_injective.comp (Set.Infinite.natEmbedding _ h).injective)) box_scalar_multiple

end
end transcendence_bounded_freeness.reduction_norm_bound
