import Target

private abbrev GridIndex (k : ℕ) := Fin (k * 2)
private abbrev Cell (k : ℕ) := GridIndex k × GridIndex k
private abbrev Edge (k : ℕ) := Cell k × Cell k

private def index {k : ℕ} (block : Fin k) (offset : Fin 2) : GridIndex k :=
  finProdFinEquiv (block, offset)

private theorem index_eq {k : ℕ} {b c : Fin k} {i j : Fin 2}
    (h : index b i = index c j) : b = c ∧ i = j := by
  exact Prod.mk.inj (finProdFinEquiv.injective h)

private def cell {k : ℕ} (b : Fin k) (i j : Fin 2) : Cell k := (index b i, index b j)

private def edge {k : ℕ} (b : Fin k) (s : Fin 2) : Edge k :=
  (cell b 0 s, cell b 1 (1 - s))

private theorem complement_twice (s : Fin 2) : 1 - (1-s) = s := sub_sub_cancel _ _

private theorem edge_nontrivial {k : ℕ} (b : Fin k) (s : Fin 2) :
    (edge b s).1 ≠ (edge b s).2 := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (index_eq (congrArg Prod.fst h)).2

private def allEdges (k : ℕ) : Finset (Edge k) :=
  Finset.univ.map ⟨fun bs : Fin k × Fin 2 => edge bs.1 bs.2, by
    rintro ⟨b,s⟩ ⟨c,t⟩ h
    have aux := index_eq (congrArg (fun e : Edge k => e.1.2) h)
    exact Prod.ext aux.1 aux.2⟩

private theorem mem_allEdges {k : ℕ} {e : Edge k} :
    e ∈ allEdges k ↔ ∃ (b : Fin k) (s : Fin 2), e = edge b s := by
  constructor
  · intro he
    rcases Finset.mem_map.mp he with ⟨⟨b,s⟩,_,h⟩
    exact ⟨b,s,h.symm⟩
  · rintro ⟨b,s,rfl⟩
    exact Finset.mem_map.mpr ⟨(b,s),Finset.mem_univ _,rfl⟩

private def endpoints {k : ℕ} (e : Edge k) : Finset (Cell k) := {e.1, e.2}

private def otherCorners {k : ℕ} (e : Edge k) : Finset (Cell k) :=
  {(e.1.1, e.2.2), (e.2.1, e.1.2)}

private theorem otherCorners_edge {k : ℕ} (b : Fin k) (s : Fin 2) :
    otherCorners (edge b s) = endpoints (edge b (1-s)) := by
  simp [otherCorners, endpoints, edge, cell]

private theorem endpoints_disjoint {k : ℕ} {b c : Fin k} {s t : Fin 2}
    (hne : edge b s ≠ edge c t) : Disjoint (endpoints (edge b s)) (endpoints (edge c t)) := by
  rw [Finset.disjoint_left]
  intro p hb hc
  simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with h | h
  · have ⟨hbc,hst⟩ := index_eq (congrArg Prod.snd h)
    exact hne (by rw [hbc,hst])
  · exact (by decide : (0 : Fin 2) ≠ 1) (index_eq (congrArg Prod.fst h)).2
  · exact (by decide : (1 : Fin 2) ≠ 0) (index_eq (congrArg Prod.fst h)).2
  · have ⟨hbc,hst⟩ := index_eq (congrArg Prod.snd h)
    have heq : s = t := by rw [← complement_twice s, hst, complement_twice]
    exact hne (by rw [hbc,heq])

private theorem occupied_cells_same_block {k : ℕ} (b c : Fin k) (i j : Fin 2)
    (h : ∃ e ∈ allEdges k, (index b i, index c j) ∈ endpoints e) : b = c := by
  obtain ⟨e, he, hmem⟩ := h
  obtain ⟨d,t,rfl⟩ := mem_allEdges.mp he
  simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with p | p
  all_goals
    have hb := (index_eq (congrArg Prod.fst p)).1
    have hc := (index_eq (congrArg Prod.snd p)).1
    exact hb.trans hc.symm

private theorem rotate_twice_implies_two {n : ℕ} (hn : 2 ≤ n)
    (h : finRotate n (finRotate n (⟨0, by omega⟩ : Fin n)) = ⟨0, by omega⟩) :
    n = 2 := by
  by_contra hn2
  have hlt : 2 < n := by omega
  cases n with
  | zero => omega
  | succ n =>
    rw [finRotate_of_lt (by omega : 0 < n), finRotate_of_lt (by omega : 1 < n)] at h
    exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)

private theorem next_edge {k : ℕ} (b : Fin k) (s : Fin 2) (f : Edge k)
    (hf : f ∈ allEdges k)
    (h : ∃ p ∈ otherCorners (edge b s), p ∈ endpoints f) :
    f = edge b (1-s) := by
  obtain ⟨c,t,rfl⟩ := mem_allEdges.mp hf
  obtain ⟨p,hp,hq⟩ := h
  rw [otherCorners_edge] at hp
  by_contra hne
  exact Finset.disjoint_left.mp (endpoints_disjoint (fun h => hne h.symm)) hp hq

private theorem row_zero_mem {k : ℕ} (b : Fin k) (s : Fin 2) :
    index b 0 ∈ (endpoints (edge b s)).image Prod.fst :=
  Finset.mem_image.mpr ⟨(edge b s).1, Finset.mem_insert_self _ _, rfl⟩

private theorem first_col_mem {k : ℕ} (b : Fin k) (s : Fin 2) :
    index b s ∈ (endpoints (edge b s)).image Prod.snd :=
  Finset.mem_image.mpr ⟨(edge b s).1, Finset.mem_insert_self _ _, rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro K
  let k := K+1
  refine ⟨k*2,k*2,∅,allEdges k, ?_⟩
  have card_edges : (allEdges k).card = k*2 := by simp [allEdges, Fintype.card_prod]
  refine ⟨by dsimp [k]; omega, le_rfl, by rw [card_edges]; dsimp [k]; omega,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_,?_⟩, Or.inl ?_⟩
  · intro e he
    obtain ⟨b,s,rfl⟩ := mem_allEdges.mp he
    exact ⟨edge_nontrivial b s, by simp⟩
  · intro e he f hf hn
    obtain ⟨b,s,rfl⟩ := mem_allEdges.mp he
    obtain ⟨c,t,rfl⟩ := mem_allEdges.mp hf
    exact endpoints_disjoint hn
  · intro i k j l hi hj h
    exact Finset.notMem_empty _ h.1
  · intro length hl cycle hinj hdep
    let rot := finRotate length
    have hnext (i : Fin length) (b : Fin k) (s : Fin 2) (hi : cycle i = edge b s) :
        cycle (rot i) = edge b (1-s) := by
      have h := hdep i
      rw [hi] at h
      exact next_edge b s _ h.2.1 h.2.2.2.2.2.2
    have hstep (i : Fin length) : cycle (rot (rot i)) = cycle i := by
      obtain ⟨b,s,hi⟩ := mem_allEdges.mp (hdep i).1
      rw [hnext (rot i) b (1-s) (hnext i b s hi), complement_twice, hi]
    refine ⟨rotate_twice_implies_two hl (hinj (hstep ⟨0, by omega⟩)), ?_⟩
    intro i
    obtain ⟨b,s,hi⟩ := mem_allEdges.mp (hdep i).1
    change endpoints (cycle (rot i)) = otherCorners (cycle i)
    rw [hnext i b s hi,hi,otherCorners_edge]
  · intro e he hnon h
    cases h (e.1.1,e.2.2) (Finset.mem_insert_self _ _)
  · intro p hp
    cases hp
  · intro e he f hf hdis
    obtain ⟨b,s,rfl⟩ := mem_allEdges.mp he
    obtain ⟨c,t,rfl⟩ := mem_allEdges.mp hf
    have hbc : b ≠ c := by
      rintro rfl
      exact Finset.disjoint_left.mp hdis.1 (row_zero_mem b s) (row_zero_mem b t)
    refine ⟨(index b 0,index c t), ?_, ?_⟩
    · apply Finset.mem_union_left
      exact Finset.mem_product.mpr ⟨row_zero_mem b s, first_col_mem c t⟩
    · rintro (hp | hp)
      · cases hp
      · exact hbc (occupied_cells_same_block b c 0 t hp)
  · let b : Fin k := ⟨0, by dsimp [k]; omega⟩
    refine ⟨edge b 0, mem_allEdges.mpr ⟨b,0,rfl⟩, ⟨?_,?_⟩, ?_⟩
    · intro h
      exact (by decide : (0 : Fin 2) ≠ 1) (index_eq h).2
    · intro h
      exact (by decide : (0 : Fin 2) ≠ 1) (index_eq h).2
    · intro p hp
      change p ∈ otherCorners (edge b 0) at hp
      rw [otherCorners_edge] at hp
      exact Or.inr ⟨edge b (1-0), mem_allEdges.mpr ⟨b,1-0,rfl⟩, hp⟩
