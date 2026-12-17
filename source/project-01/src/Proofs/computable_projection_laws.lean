import Proofs.integral_closure_computability

set_option linter.unusedSectionVars false

namespace number_field_discriminant_height_bounds

open number_field_discriminant_height_bounds.K MvPolynomial

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] {R : Type} [CommRing R] [Algebra R algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_surjection_class R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {F G : A → ∀ i, (ι → Ω i) → Ω i} {P Q : A → ∀ i, (ι → Ω i) → Prop}

theorem bounded_degree_condition_witness_weighted_valuation.G_base_variable (k : ι) : bounded_degree_condition_witness_weighted_valuation e fun (_ : A) _ x => x k :=
  fun n => periodicity_data_structure.G_base_variable (Computable.const (n k))

theorem bounded_degree_condition_witness_weighted_valuation.computable_rep_preserved_under_eq (h : bounded_degree_condition_witness_weighted_valuation e F) (k : ∀ a i v, F a i v = G a i v) : bounded_degree_condition_witness_weighted_valuation e G :=
  fun n => (h n).computable_rep_preserved_under_eq fun _ _ _ => k _ _ _

theorem bounded_degree_condition_witness_weighted_valuation.comp (h : bounded_degree_condition_witness_weighted_valuation e F) {g : B → A} (hg : Computable g) : bounded_degree_condition_witness_weighted_valuation e fun b i v => F (g b) i v :=
  fun n => (h n).comp hg

theorem bounded_degree_condition_witness_weighted_valuation.const_nat_is_pred {c : A → R} (h : Computable fun a => algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic (c a)) :
    bounded_degree_condition_witness_weighted_valuation e fun a i (_ : ι → Ω i) => e i (c a) :=
  fun _ => periodicity_data_structure.const_nat_is_pred h

theorem bounded_degree_condition_witness_weighted_valuation.padic_alg_cl_nat_cast {n : A → ℕ} (h : Computable n) : bounded_degree_condition_witness_weighted_valuation e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => periodicity_data_structure.padic_alg_cl_nat_cast h

theorem bounded_degree_condition_witness_weighted_valuation.int {n : A → ℤ} (h : Computable n) : bounded_degree_condition_witness_weighted_valuation e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => periodicity_data_structure.int h

theorem bounded_degree_condition_witness_weighted_valuation.zero_2 : bounded_degree_condition_witness_weighted_valuation e fun (_ : A) i (_ : ι → Ω i) => (0 : Ω i) :=
  fun _ => periodicity_data_structure.zero_2

theorem bounded_degree_condition_witness_weighted_valuation.one_2 : bounded_degree_condition_witness_weighted_valuation e fun (_ : A) i (_ : ι → Ω i) => (1 : Ω i) :=
  fun _ => periodicity_data_structure.one_2

theorem bounded_degree_condition_witness_weighted_valuation.computable_of_nat (n : ℕ) [n.AtLeastTwo] :
    bounded_degree_condition_witness_weighted_valuation e fun (_ : A) i (_ : ι → Ω i) => (OfNat.ofNat n : Ω i) :=
  fun _ => periodicity_data_structure.computable_of_nat _

theorem bounded_degree_condition_witness_weighted_valuation.add (h : bounded_degree_condition_witness_weighted_valuation e F) (k : bounded_degree_condition_witness_weighted_valuation e G) : bounded_degree_condition_witness_weighted_valuation e fun a i v => F a i v + G a i v :=
  fun n => (h n).add (k n)

theorem bounded_degree_condition_witness_weighted_valuation.mul (h : bounded_degree_condition_witness_weighted_valuation e F) (k : bounded_degree_condition_witness_weighted_valuation e G) : bounded_degree_condition_witness_weighted_valuation e fun a i v => F a i v * G a i v :=
  fun n => (h n).mul (k n)

theorem bounded_degree_condition_witness_weighted_valuation.sub_2 (h : bounded_degree_condition_witness_weighted_valuation e F) (k : bounded_degree_condition_witness_weighted_valuation e G) : bounded_degree_condition_witness_weighted_valuation e fun a i v => F a i v - G a i v :=
  fun n => (h n).sub_2 (k n)

theorem bounded_degree_condition_witness_weighted_valuation.map_div_2 (h : bounded_degree_condition_witness_weighted_valuation e F) (k : bounded_degree_condition_witness_weighted_valuation e G) : bounded_degree_condition_witness_weighted_valuation e fun a i v => F a i v / G a i v :=
  fun n => (h n).map_div_2 (k n)

theorem bounded_degree_condition_witness_weighted_valuation.int_neg_primrec (h : bounded_degree_condition_witness_weighted_valuation e F) : bounded_degree_condition_witness_weighted_valuation e fun a i v => -F a i v :=
  fun n => (h n).int_neg_primrec

theorem bounded_degree_condition_witness_weighted_valuation.inv_2 (h : bounded_degree_condition_witness_weighted_valuation e F) : bounded_degree_condition_witness_weighted_valuation e fun a i v => (F a i v)⁻¹ :=
  fun n => (h n).inv_2

theorem bounded_degree_condition_witness_weighted_valuation.pow (h : bounded_degree_condition_witness_weighted_valuation e F) {n : A → ℕ} (hn : Computable n) : bounded_degree_condition_witness_weighted_valuation e fun a i v => F a i v ^ n a :=
  fun m => (h m).pow hn

theorem bounded_degree_condition_witness_weighted_valuation.computable_if_computable_function_closure_5 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : bounded_degree_condition_witness_weighted_valuation e F) (k : bounded_degree_condition_witness_weighted_valuation e G) :
    bounded_degree_condition_witness_weighted_valuation e fun a i v => if q a then F a i v else G a i v :=
  fun n => periodicity_data_structure.computable_if_computable_function_closure_5 hq (h n) (k n)

theorem bounded_degree_condition_witness_weighted_valuation.padic_alg_cl_list_sum {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : bounded_degree_condition_witness_weighted_valuation e F) {l : A → List B}
    (hl : Computable l) : bounded_degree_condition_witness_weighted_valuation e fun a i v => ((l a).map fun b => F (a, b) i v).sum :=
  fun n => (h n).padic_alg_cl_list_sum hl

theorem bounded_degree_condition_witness_weighted_valuation.list_prod_x {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : bounded_degree_condition_witness_weighted_valuation e F) {l : A → List B}
    (hl : Computable l) : bounded_degree_condition_witness_weighted_valuation e fun a i v => ((l a).map fun b => F (a, b) i v).prod :=
  fun n => (h n).list_prod_x hl

theorem bounded_degree_condition_witness_weighted_valuation.finsum_x {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : bounded_degree_condition_witness_weighted_valuation e F) {n : A → ℕ}
    (hn : Computable n) : bounded_degree_condition_witness_weighted_valuation e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).finsum_x hn

theorem bounded_degree_condition_witness_weighted_valuation.finprod_2 {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : bounded_degree_condition_witness_weighted_valuation e F) {n : A → ℕ}
    (hn : Computable n) : bounded_degree_condition_witness_weighted_valuation e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).finprod_2 hn

theorem bounded_degree_condition_witness_weighted_valuation.fintype_sum [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, bounded_degree_condition_witness_weighted_valuation e (F k)) :
    bounded_degree_condition_witness_weighted_valuation e fun a i v => ∑ k, F k a i v :=
  fun n => periodicity_data_structure.fintype_sum fun k => h k n

theorem bounded_degree_condition_witness_weighted_valuation.fintype_prod_2 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, bounded_degree_condition_witness_weighted_valuation e (F k)) :
    bounded_degree_condition_witness_weighted_valuation e fun a i v => ∏ k, F k a i v :=
  fun n => periodicity_data_structure.fintype_prod_2 fun k => h k n

theorem bounded_degree_condition_witness_weighted_valuation.eq (h : bounded_degree_condition_witness_weighted_valuation e F) (k : bounded_degree_condition_witness_weighted_valuation e G) : indexed_computable_predicate_family e fun a i v => F a i v = G a i v :=
  fun n => (h n).eq (k n)

theorem indexed_computable_predicate_family.congr (h : indexed_computable_predicate_family e P) (k : ∀ a i v, P a i v ↔ Q a i v) : indexed_computable_predicate_family e Q :=
  fun n => (h n).congr fun _ _ _ => k _ _ _

theorem indexed_computable_predicate_family.comp (h : indexed_computable_predicate_family e P) {g : B → A} (hg : Computable g) : indexed_computable_predicate_family e fun b i v => P (g b) i v :=
  fun n => (h n).comp hg

theorem indexed_computable_predicate_family.of_computable_pred {q : A → Prop} (hq : ComputablePred q) : indexed_computable_predicate_family e fun a i (_ : ι → Ω i) => q a :=
  fun _ => dual_basis_structure_galois_valuation_descent.of_computable_pred hq

theorem indexed_computable_predicate_family.decode_list_nat (q : Prop) [Decidable q] : indexed_computable_predicate_family e fun (_ : A) i (_ : ι → Ω i) => q :=
  fun _ => dual_basis_structure_galois_valuation_descent.decode_list_nat q

theorem indexed_computable_predicate_family.holds_for_neg (h : indexed_computable_predicate_family e P) : indexed_computable_predicate_family e fun a i v => ¬ P a i v :=
  fun n => (h n).holds_for_neg

theorem indexed_computable_predicate_family.holds_for_and (h : indexed_computable_predicate_family e P) (k : indexed_computable_predicate_family e Q) : indexed_computable_predicate_family e fun a i v => P a i v ∧ Q a i v :=
  fun n => (h n).holds_for_and (k n)

theorem indexed_computable_predicate_family.or_2 (h : indexed_computable_predicate_family e P) (k : indexed_computable_predicate_family e Q) : indexed_computable_predicate_family e fun a i v => P a i v ∨ Q a i v :=
  fun n => (h n).or_2 (k n)

theorem indexed_computable_predicate_family.holds_for_imp (h : indexed_computable_predicate_family e P) (k : indexed_computable_predicate_family e Q) : indexed_computable_predicate_family e fun a i v => P a i v → Q a i v :=
  fun n => (h n).holds_for_imp (k n)

theorem indexed_computable_predicate_family.iff (h : indexed_computable_predicate_family e P) (k : indexed_computable_predicate_family e Q) : indexed_computable_predicate_family e fun a i v => P a i v ↔ Q a i v :=
  fun n => (h n).iff (k n)

theorem indexed_computable_predicate_family.computable_forall_list {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : indexed_computable_predicate_family e P) {l : A → List B}
    (hl : Computable l) : indexed_computable_predicate_family e fun a i v => ∀ b ∈ l a, P (a, b) i v :=
  fun n => (h n).computable_forall_list hl

theorem indexed_computable_predicate_family.exists_list {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : indexed_computable_predicate_family e P) {l : A → List B}
    (hl : Computable l) : indexed_computable_predicate_family e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  fun n => (h n).exists_list hl

theorem indexed_computable_predicate_family.forall_nat_bounded {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : indexed_computable_predicate_family e P) {n : A → ℕ}
    (hn : Computable n) : indexed_computable_predicate_family e fun a i v => ∀ k < n a, P (a, k) i v :=
  fun m => (h m).forall_nat_bounded hn

theorem indexed_computable_predicate_family.exists_nat_bounded {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : indexed_computable_predicate_family e P) {n : A → ℕ}
    (hn : Computable n) : indexed_computable_predicate_family e fun a i v => ∃ k < n a, P (a, k) i v :=
  fun m => (h m).exists_nat_bounded hn

theorem indexed_computable_predicate_family.holds_for_finite_forall [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, indexed_computable_predicate_family e (P k)) :
    indexed_computable_predicate_family e fun a i v => ∀ k, P k a i v :=
  fun n => dual_basis_structure_galois_valuation_descent.holds_for_finite_forall fun k => h k n

theorem indexed_computable_predicate_family.exists_finite [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, indexed_computable_predicate_family e (P k)) :
    indexed_computable_predicate_family e fun a i v => ∃ k, P k a i v :=
  fun n => dual_basis_structure_galois_valuation_descent.exists_finite fun k => h k n

theorem indexed_computable_predicate_family.lift_to_extended_index {e : ∀ i, algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω i} (h : indexed_computable_predicate_family (fun i => (e i).comp (algebraMap R algebraic_closure_Q_galois_stabilizer_arithmetic)) P) : indexed_computable_predicate_family e P :=
  fun n => (h n).lift_to_extended_index

theorem indexed_computable_predicate_family.pull {J : Type 1} (h : indexed_computable_predicate_family e P) (s : J → I) :
    indexed_computable_predicate_family (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v :=
  fun n => (h n).pull s

theorem bounded_degree_condition_witness_weighted_valuation.sum_option_equiv (h : bounded_degree_condition_witness_weighted_valuation e F) (s : ι → κ) : bounded_degree_condition_witness_weighted_valuation e fun a i x => F a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem indexed_computable_predicate_family.sum_option_equiv (h : indexed_computable_predicate_family e P) (s : ι → κ) : indexed_computable_predicate_family e fun a i x => P a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem indexed_computable_predicate_family.adjugate_matrix_from_b [Finite ι] (h : indexed_computable_predicate_family e P) {n : A → ι → ℕ} (hn : ∀ k, Computable (n · k)) :
    dual_basis_structure_galois_valuation_descent e fun a i v => P a i fun k => v (n a k) := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ((h fun k => ε k).multi_poly_index_map (g := fun x => (List.ofFn fun j => n x.1 (ε.symm j)).getD x.2 0)
    (prime_ideal_containment_set.computable_list_getD_computable_function_closure_5 (Computable.list_ofFn fun j => (hn _).comp Computable.fst) Computable.snd
      (Computable.const 0))).congr fun a i v => ?_
  simp

theorem computable_fun_split_exists {r : ℕ} (ε : κ ≃ Fin r) {Q : A → ∀ i, (ℕ → Ω i) → (κ → Ω i) → Prop}
    (h : dual_basis_structure_galois_valuation_descent e fun a i V => Q a i (fun j => V (r + j)) fun k => V (ε k)) :
    dual_basis_structure_galois_valuation_descent e fun a i v => ∃ y, Q a i v y := by
  refine (h.computable_exists_list_shift (Computable.const r)).congr fun a i v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, q⟩
    simp only [list_append_stream_beyond_length hw] at q
    exact ⟨_, q⟩
  · rintro ⟨y, q⟩
    have hw : (List.ofFn fun j => y (ε.symm j)).length = r := List.length_ofFn
    refine ⟨_, hw, ?_⟩
    simp only [list_append_stream_beyond_length hw]
    convert q using 2 with k
    rw [list_append_stream_within_bounds _ (hw.symm ▸ (ε k).2)]
    simp

theorem indexed_computable_predicate_family.ex [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : indexed_computable_predicate_family e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    indexed_computable_predicate_family e fun a i x => ∃ y, P a i x y := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  exact fun n => computable_fun_split_exists ε (Q := fun a i v y => P a i (fun k => v (n k)) y)
    (h (Sum.elim (fun k => r + n k) fun k => ε k))

theorem indexed_computable_predicate_family.all [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : indexed_computable_predicate_family e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    indexed_computable_predicate_family e fun a i x => ∀ y, P a i x y :=
  (indexed_computable_predicate_family.ex (P := fun a i x y => ¬ P a i x y) h.holds_for_neg).holds_for_neg.congr fun _ _ _ => by simp

theorem indexed_computable_predicate_family.ae_exists_of_option {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : indexed_computable_predicate_family e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    indexed_computable_predicate_family e fun a i x => ∃ y, P a i x y :=
  (indexed_computable_predicate_family.ex (κ := Unit) (P := fun a i x y => P a i x (y ()))
    (h.sum_option_equiv fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit))).congr fun _ _ _ =>
      ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun _ => y, q⟩⟩

theorem indexed_computable_predicate_family.ae_forall_of_option {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : indexed_computable_predicate_family e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    indexed_computable_predicate_family e fun a i x => ∀ y, P a i x y :=
  (indexed_computable_predicate_family.ae_exists_of_option (P := fun a i x y => ¬ P a i x y) h.holds_for_neg).holds_for_neg.congr fun _ _ _ => by simp

theorem indexed_computable_predicate_family.ae_exists_of_split_prod {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : indexed_computable_predicate_family e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    indexed_computable_predicate_family e fun a i x => ∃ y, P a i x y :=
  (indexed_computable_predicate_family.ex (κ := κ × κ') (P := fun a i x y => P a i x fun k l => y (k, l)) h).congr fun _ _ _ =>
    ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun z => y z.1 z.2, q⟩⟩

theorem indexed_computable_predicate_family.holds_for_all_curried {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : indexed_computable_predicate_family e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    indexed_computable_predicate_family e fun a i x => ∀ y, P a i x y :=
  (indexed_computable_predicate_family.ae_exists_of_split_prod (P := fun a i x y => ¬ P a i x y) h.holds_for_neg).holds_for_neg.congr fun _ _ _ => by simp

theorem indexed_computable_predicate_family.subst [Finite ι] (h : indexed_computable_predicate_family e P) {t : ι → A → ∀ i, (κ → Ω i) → Ω i} (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e (t k)) :
    indexed_computable_predicate_family e fun a i x => P a i fun k => t k a i x :=
  (indexed_computable_predicate_family.ex (P := fun a i x y => (∀ k, y k = t k a i x) ∧ P a i y)
    ((indexed_computable_predicate_family.holds_for_finite_forall fun k => (bounded_degree_condition_witness_weighted_valuation.G_base_variable (Sum.inr k : κ ⊕ ι)).eq ((ht k).sum_option_equiv Sum.inl)).holds_for_and
      (h.sum_option_equiv Sum.inr))).congr fun _ _ _ =>
    ⟨fun ⟨_, q, p⟩ => (funext q : _ = _) ▸ p, fun p => ⟨_, fun _ => rfl, p⟩⟩

theorem indexed_computable_predicate_family.fun [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i} (hs : ∀ k, bounded_degree_condition_witness_weighted_valuation e fun a i x => s a i x k)
    (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e fun a i x => t a i x k) : indexed_computable_predicate_family e fun a i x => s a i x = t a i x :=
  (indexed_computable_predicate_family.holds_for_finite_forall fun k => (hs k).eq (ht k)).congr fun _ _ _ => funext_iff.symm

theorem indexed_computable_predicate_family.to_int_finsupp [Finite κ] (s t : κ → ι) :
    indexed_computable_predicate_family e fun (_ : A) _ x => (fun k => x (s k)) = fun k => x (t k) :=
  indexed_computable_predicate_family.fun (fun k => bounded_degree_condition_witness_weighted_valuation.G_base_variable (s k)) fun k => bounded_degree_condition_witness_weighted_valuation.G_base_variable (t k)

theorem indexed_computable_predicate_family.reindex_preserves_property_constructible_predicate_algebraic_geometry [Finite κ] (s : κ → ι) : indexed_computable_predicate_family e fun (_ : A) _ x => (fun k => x (s k)) = 0 :=
  indexed_computable_predicate_family.fun (t := fun _ _ _ => 0) (fun k => bounded_degree_condition_witness_weighted_valuation.G_base_variable (s k)) fun _ => bounded_degree_condition_witness_weighted_valuation.zero_2

theorem indexed_computable_predicate_family.ae_proportional [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i}
    (hs : ∀ k, bounded_degree_condition_witness_weighted_valuation e fun a i x => s a i x k) (ht : ∀ k, bounded_degree_condition_witness_weighted_valuation e fun a i x => t a i x k) :
    indexed_computable_predicate_family e fun a i x => ∃ c : Ω i, s a i x = c • t a i x :=
  indexed_computable_predicate_family.ae_exists_of_option (P := fun a i x c => s a i x = c • t a i x)
    (indexed_computable_predicate_family.fun (fun k => (hs k).sum_option_equiv some) fun k => (bounded_degree_condition_witness_weighted_valuation.G_base_variable none).mul ((ht k).sum_option_equiv some))

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [prime_ideal_containment_set.computable_ring] in
theorem encard_le_iff_enumerable {T : Type} (d : T) (S : Set T) (n : ℕ) :
    S.encard ≤ n ↔ ∃ W : ℕ → T, ∀ y ∈ S, ∃ j < n, y = W j := by
  constructor
  · intro h
    have f := Set.finite_of_encard_le_coe h
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, ← Finset.length_toList] at h
    refine ⟨fun j => f.toFinset.toList.getD j d, fun y hy => ?_⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (f.mem_toFinset.2 hy))
    exact ⟨j, hj.trans_le h, e.symm.trans (List.getD_eq_getElem _ _ hj).symm⟩
  · rintro ⟨W, h⟩
    refine (Set.encard_le_encard (t := W '' (Finset.range n : Set ℕ)) fun y hy => ?_).trans
      ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]))
    obtain ⟨j, hj, e⟩ := h y hy
    exact ⟨j, by simpa using hj, e.symm⟩

theorem indexed_computable_predicate_family.card [Finite ι] [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : indexed_computable_predicate_family e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k))
    {n : A → ℕ} (hn : Computable n) : indexed_computable_predicate_family e fun a i x => {y | P a i x y}.encard ≤ n a := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  intro N
  have h1 : dual_basis_structure_galois_valuation_descent e fun a i V => P a i (fun k => V (r + (n a * r + N k))) fun k => V (ε k) :=
    h.adjugate_matrix_from_b (n := fun a => Sum.elim (fun k => r + (n a * r + N k)) fun k => ε k) (by
      rintro (k | k)
      · exact prime_ideal_containment_set.add (Computable.const _) (prime_ideal_containment_set.add (prime_ideal_containment_set.mul hn (Computable.const _))
          (Computable.const _))
      · exact Computable.const _)
  have h2 : dual_basis_structure_galois_valuation_descent e fun a i V => ∃ j < n a, ∀ k, V (ε k) = V (r + (j * r + ε k)) :=
    dual_basis_structure_galois_valuation_descent.exists_nat_bounded (P := fun x i V => ∀ k, V (ε k) = V (r + (x.2 * r + ε k)))
      (dual_basis_structure_galois_valuation_descent.holds_for_finite_forall fun k => (periodicity_data_structure.G_base_variable (Computable.const _)).eq (periodicity_data_structure.G_base_variable (prime_ideal_containment_set.add (Computable.const _)
        (prime_ideal_containment_set.add (prime_ideal_containment_set.mul Computable.snd (Computable.const _)) (Computable.const _))))) hn
  have h3 := (computable_fun_split_exists ε (Q := fun a i V y => ¬ (P a i (fun k => V (n a * r + N k)) y →
    ∃ j < n a, ∀ k, y k = V (j * r + ε k))) (h1.holds_for_imp h2).holds_for_neg).holds_for_neg
  refine (h3.computable_exists_list_shift (prime_ideal_containment_set.mul hn (Computable.const r))).congr fun a i v => ?_
  refine Iff.trans ?_ (encard_le_iff_enumerable 0 _ _).symm
  simp only [not_exists, not_not]
  constructor
  · rintro ⟨w, hw, q⟩
    simp only [list_append_stream_beyond_length hw] at q
    exact ⟨fun j k => primrec_fst_of_tuple w v (j * r + ε k), fun y hy => (q y hy).imp fun j p => ⟨p.1, funext p.2⟩⟩
  · rintro ⟨W, q⟩
    let w := (List.range (n a * r)).map fun m =>
      if c : m % r < r then W (m / r) (ε.symm ⟨_, c⟩) else 0
    have hw : w.length = n a * r := by simp [w]
    refine ⟨w, hw, fun y hy => ?_⟩
    simp only [list_append_stream_beyond_length hw] at hy
    refine (q y hy).imp fun j p => ⟨p.1, fun k => ?_⟩
    have l := (ε k).2
    have m1 : (j * r + ε k) % r = ε k := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l]
    have rho_inv_mul_eq_one : (j * r + ε k) / r = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, zero_add]
    rw [p.2, list_append_stream_within_bounds _ (by rw [hw]; nlinarith [p.1])]
    simp [w, m1, rho_inv_mul_eq_one]

macro "tmn" : tactic => `(tactic| repeat' first
  | assumption | exact bounded_degree_condition_witness_weighted_valuation.G_base_variable _ | exact bounded_degree_condition_witness_weighted_valuation.zero_2 | exact bounded_degree_condition_witness_weighted_valuation.one_2 | exact bounded_degree_condition_witness_weighted_valuation.computable_of_nat _
  | refine bounded_degree_condition_witness_weighted_valuation.add ?_ ?_ | refine bounded_degree_condition_witness_weighted_valuation.sub_2 ?_ ?_ | refine bounded_degree_condition_witness_weighted_valuation.mul ?_ ?_ | refine bounded_degree_condition_witness_weighted_valuation.map_div_2 ?_ ?_
  | refine bounded_degree_condition_witness_weighted_valuation.int_neg_primrec ?_ | refine bounded_degree_condition_witness_weighted_valuation.inv_2 ?_ | refine bounded_degree_condition_witness_weighted_valuation.pow ?_ (Computable.const _)
  | refine bounded_degree_condition_witness_weighted_valuation.fintype_sum fun _ => ?_ | refine bounded_degree_condition_witness_weighted_valuation.fintype_prod_2 fun _ => ?_)

macro "tactic_macro" : tactic => `(tactic| repeat' first
  | assumption | exact indexed_computable_predicate_family.to_int_finsupp _ _ | exact indexed_computable_predicate_family.reindex_preserves_property_constructible_predicate_algebraic_geometry _
  | refine indexed_computable_predicate_family.holds_for_neg ?_ | refine indexed_computable_predicate_family.holds_for_and ?_ ?_ | refine indexed_computable_predicate_family.or_2 ?_ ?_ | refine indexed_computable_predicate_family.iff ?_ ?_
  | refine indexed_computable_predicate_family.holds_for_imp ?_ ?_ | refine indexed_computable_predicate_family.ae_forall_of_option ?_ | refine indexed_computable_predicate_family.ae_exists_of_option ?_ | refine indexed_computable_predicate_family.holds_for_all_curried ?_
  | refine indexed_computable_predicate_family.ae_exists_of_split_prod ?_ | refine indexed_computable_predicate_family.all ?_ | refine indexed_computable_predicate_family.ex ?_
  | refine indexed_computable_predicate_family.holds_for_finite_forall fun _ => ?_ | refine indexed_computable_predicate_family.exists_finite fun _ => ?_ | exact indexed_computable_predicate_family.decode_list_nat _)

example : indexed_computable_predicate_family e fun (_ : A) i (x : Fin 2 → Ω i) => ∀ y : Fin 2 → Ω i, y ≠ 0 → ∃ z : Fin 2 → Ω i,
    ∀ k : Fin 3, z = y ∨ (fun j => x j) = z ∧ k = 0 := by
  tactic_macro

end number_field_discriminant_height_bounds
