import Proofs.bounded_degree_transcendence
import Proofs.alg_indep_equiv

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.unit_group_valuation_control
open MvPolynomial IntermediateField Set

theorem move (up : ultrafilter_limit_structure_probabilistic_independence_bounds_2) {k W V L : Type} [Field k] [Field W] [Field V] [Field L] [Algebra k W] [Algebra k V] [Algebra k L] [IsAlgClosed k] [CharZero k] (e : W ≃ₐ[k] V) (j : V →ₐ[k] L)
    {m C N s r : ℕ} {κ : Fin C → k} {ξ : Fin N → L} {η : Fin s ⊕ Fin r → W} {f : Option (Fin r) → W} (h : transcendence_basis_witness m κ ξ (j.comp (e : W →ₐ[k] V)) η f) : transcendence_basis_witness m κ ξ j (e ∘ η) (e ∘ f) :=
  ⟨gen e h.1, transcendence_basis_from_generic e h.2.1, is_unit_of_is_unit_submodule e h.2.2.1, h.2.2.2.1, fun o p => h.2.2.2.2 o (make_tuple e (P := fun u g => cross_term_type k u m g)
    (up k k W V (e.symm : V →ₐ[k] W) inferInstance (adjugate_matrix_from_b e) (Fin r) (e ∘ η ∘ .inr) m (e (f o)) p))⟩

theorem valuation_compatibility_result (up : transcendence_main_conjectures.ultrafilter_limit_structure_probabilistic_independence_bounds_2) (full_closure_structure_instance : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) : transcendence_main_conjectures.main_conclusion_chain_transcendence_main_conjectures := by
  rintro ⟨G, g1, g2⟩ ⟨H, h1, h2⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((full_closure_structure_instance _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((full_closure_structure_instance _ _).2 a b).2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  have o : Computable fun _ : ℕ => 1 := Computable.const 1
  have c : Computable fun σ => H (σ + G σ + σ + G σ + σ) := h1.comp (ad (ad (ad (ad i g1) i) g1) i)
  refine ⟨⟨_, ad (mu (mu (ad i o) (ad i o)) c) o, fun k L _ _ _ _ _ σ N X ξ l curry_pair id ge => ?_⟩, ⟨_, ad c o, fun k L _ _ _ _ _ σ N X ξ l curry_pair id ge W _ _ lv => ?_⟩⟩
  · have a := unit_is_type_fn (fun p : ℕ × ℕ => {W : IntermediateField k L | ∃ (κ : Fin (G σ) → k) (η : Fin (G σ) ⊕ Fin p.1 → W) (f : Option (Fin p.1) → W), transcendence_basis_witness p.2 κ ξ W.val η f})
      (Finset.range (σ + 1) ×ˢ Finset.range (σ + 1)) (c := H (σ + G σ + σ + G σ + σ)) fun p m => fg_implies_finite_span fun W w => by
        choose κ η f w using w
        have m1 := Finset.mem_range.1 (Finset.mem_product.1 m).1
        have rho_inv_mul_eq_one := Finset.mem_range.1 (Finset.mem_product.1 m).2
        obtain ⟨i, j, u, v, -⟩ := h2 _ k L p.2 (G σ) N (G σ) p.1 ξ W κ η f trivial (by omega) w
        exact ⟨i, j, u, v⟩
    rw [Finset.card_product, Finset.card_range] at a
    beta_reduce
    rw [Nat.cast_succ]
    refine (encard_le_encard fun W lv => ?_).trans ((encard_insert_le _ ⊥).trans (add_le_add a le_rfl))
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨r, r1, m, m1, η, f, w⟩ := (g2 σ).2 k L W N l X ξ curry_pair id ge lv ⟨W.val⟩ (mt count_in_set n)
    obtain ⟨κ, w⟩ := w W.val
    exact mem_iUnion₂.2 ⟨(r, m), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le r1), Finset.mem_range.2 (Nat.lt_succ_of_le m1)⟩, κ, η, f, w⟩
  rw [← encard_univ]
  rcases isEmpty_or_nonempty (W →ₐ[k] L) with e | e
  · rw [eq_empty_of_isEmpty (univ : Set (W →ₐ[k] L)), encard_empty]
    exact bot_le
  by_cases t : (⊤ : IntermediateField k W) = ⊥
  · exact fg_implies_finite_span fun j _ => ⟨0, 1, zero_ne_one, ext (η := (Empty.elim : Empty → W)) (top_unique (t.le.trans bot_le)) fun o => o.elim⟩
  obtain ⟨r, r1, m, m1, η, f, w⟩ := (g2 σ).2 k L W N l X ξ curry_pair id ge lv e t
  refine (fg_implies_finite_span (c := H (σ + G σ + σ + G σ + σ)) fun j _ => ?_).trans (Nat.cast_le.2 (Nat.le_succ _))
  choose κ w using w
  choose V ε q using fun i => height_range_card (j i)
  obtain ⟨i, i', u, -, v⟩ := h2 _ k L m (G σ) N (G σ) r ξ V (fun i => κ (j i)) (fun i => ε i ∘ η) (fun i => ε i ∘ f) trivial (by omega) fun i =>
    move up (ε i) (V i).val (by rw [q]; exact w (j i))
  refine ⟨i, i', u, ext (w (j i)).1 fun o => ?_⟩
  rw [← q i, ← q i']
  exact v.resolve_right (fun n => n ((kernel_ideal_uniqueness (ε i) η).trans (kernel_ideal_uniqueness (ε i') η).symm)) o
end transcendence_main_conjectures.unit_group_valuation_control
