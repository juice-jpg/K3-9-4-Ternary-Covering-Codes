import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck040OKc5760 : Span terminate 5760 5784:=spanProof terminate 5760 24 (by decide +kernel)
theorem OysterDeck040OKc5784 : Span terminate 5784 5808:=spanProof terminate 5784 24 (by decide +kernel)
theorem OysterDeck040OKc5808 : Span terminate 5808 5832:=spanProof terminate 5808 24 (by decide +kernel)
theorem OysterDeck040OKc5832 : Span terminate 5832 5856:=spanProof terminate 5832 24 (by decide +kernel)
theorem OysterDeck040OKc5856 : Span terminate 5856 5880:=spanProof terminate 5856 24 (by decide +kernel)
theorem OysterDeck040OKc5880 : Span terminate 5880 5904:=spanProof terminate 5880 24 (by decide +kernel)
theorem OysterDeck040OK : Span terminate 5760 5904:=(spanJoin (spanJoin OysterDeck040OKc5760 (spanJoin OysterDeck040OKc5784 OysterDeck040OKc5808)) (spanJoin OysterDeck040OKc5832 (spanJoin OysterDeck040OKc5856 OysterDeck040OKc5880)))
end K3.Oyster
