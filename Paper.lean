-- Index: the paper's definitions and results, by section
import GradeSound

-- §2 Overview: drain and cat (λG)
#check @FileIO.Monadic.drain
#check @FileIO.Monadic.cat
#check @FileIO.Monadic.cat_safe                     -- no trace reads a closed file
#check @FileIO.Monadic.cat_finished                 -- finished words lie in open·(read·print)⋆·read·close

-- §3 Trees
#check @Free                                        -- Def. 3.1, freer monad
#check @Tr                                          -- Def. 3.1, traces
#check @TPoMonoid                                   -- Def. 3.2, typed pomonoid
#check @TKA                                         -- typed Kleene algebra: zero, union and star
#check @Sig                                         -- operations with dom, cod and gr
#check @Word                                        -- w composes from κ₁
#check @GrType                                      -- Def. 3.3, graded types
#check @Graded                                      -- Def. 3.3, their coercion
#check @FlexMonad                                   -- Def. 3.3, flexibly graded monads
#check @FreeE                                       -- Def. 3.4, flexibly graded freer monad
#check @FreeE.bind
#check @FreeE.erase                                 -- Def. 3.5, erasure of trees
#check @FreeE.erase_bind                            -- Lemma 3.6
#check @trace_bound                                 -- Thm. 3.7
#check @tree_bound                                  -- Cor. 3.8
#check @Regular.RegExp                              -- Ex. 3.9, regular languages over a single grade type
#check @Regular.Words                               -- operations with their one-letter languages
#check @Regular.gr_letter                           -- gr o = {o}
#check @Regular.gr_word                            -- gr w = {w}
#check @Regular.remaining_in_derivative             -- the remaining grade lies in w⁻¹e
#check @Regular.finished_in_grade                   -- a finished word lies in e
#check @Regular.empty_remaining                     -- an empty remaining grade constrains nothing

-- §4 A recipe for grade soundness
#check @GradeStep                                   -- Def. 4.1
#check @GradeStep.run                               -- Def. 4.2
#check @GradeStep.run_bound                         -- Cor. 4.3
#check @Erasure                                     -- Def. 4.4
#check @Erasure.erase_run                           -- Lemma 4.5
#check @Erasure.grade_soundness                     -- Thm. 4.6

-- §5 Graded monadic PCF, λG
#check @GPCF.Tm
#check @GPCF.Ty.I                                   -- Def. 5.1
#check @GPCF.step
#check @GPCF.progress                               -- Lemma 5.2
#check @GPCF.Ty.run                                 -- Def. 4.2 at monadic types; iterated step⁺ otherwise
#check @GPCF.type_soundness                         -- Thm. 5.3

-- §6 Soundness for ungraded terms
#check @GPCF.Ty.erase                               -- Def. 6.1
#check @GPCF.Tm.erase
#check @GPCF.eraseI
#check @GPCF.erase_step                             -- Lemma 6.2
#check @GPCF.erase_value
#check @GPCF.grade_soundness                        -- Thm. 6.4

-- §7 Examples
#check @Typing.ofOps                                -- §7.1, typed languages of operations
#check @Locks.transfer
#check @Locks.teller
#check @Locks.no_acq_1_holding_2                    -- acq₂; acq₁ has no grade
#check @Locks.safe                                  -- a run in L fails only off the discipline
#check @Locks.lock_safety                           -- Cor. 7.1
#check @Locks.teller_safe
#check @Locks.releases
#check @Hoare                                       -- §7.2, relations with Hoare triples
#check @Triples.Op                                  -- copies for every triple, and skip
#check @Triples.run_trace
#check @Triples.partial_correctness                 -- Cor. 7.2
#check @Triples.in_flight
#check @Bank.mover
#check @Bank.mover_total
#check @Bank.mover_in_flight                        -- total n or n − 1
#check @MPCF.trace_ops                              -- a run performs only the operations of its term
#check @Typing.cost                                 -- §7.3, budgets
#check @Budgets.pay
#check @Budgets.notify
#check @Budgets.logger
#check @Budgets.cost_le
#check @Budgets.finished_cost_le
#check @Budgets.spend_le

-- §8.2 Effectful PCF
#check @FileIO.Effectful.drain
#check @FileIO.Effectful.withFile
#check @FileIO.Effectful.cat                        -- withFile drain 0 at the effect of cat

-- §9 Mechanization: the surface syntax and the grade solver
#check @GPCF.synth
#check @EPCF.synth

-- App. A Monadic PCF, λM
#check @MPCF.step
#check @MPCF.progress
#check @MPCF.type_soundness

-- App. B Grade quantification, λG∀
#check @PGPCF.Tm
#check @PGPCF.step
#check @PGPCF.progress
#check @PGPCF.type_soundness
#check @PGPCF.grade_bound                           -- Thm. B.1

-- App. C Effectful PCF, λE, and its erasure to λV
#check @VPCF.Tm
#check @VPCF.step
#check @EPCF.Tm
#check @EPCF.step
#check @EPCF.progress                               -- Lemma C.1
#check @EPCF.type_soundness
#check @EPCF.erase_step                             -- Lemma C.2
#check @EPCF.erase_value
#check @EPCF.effect_soundness                       -- Thm. C.3

-- App. D Running in other monads
#check @FreeE.init
#check @Refines                                     -- Def. D.1
#check @FreeE.refines
#check @Refines.init_erase                          -- Lemma D.2
#check @GPCF.transfer                               -- Thm. D.3
#check @Free.init_node                              -- init is the identity for Free
#check @FreeE.init_self                             -- init is the identity for Free^E
#check @FreeE.refines_transfer                      -- Thm. D.3 for Free^E is Lemma 4.5
